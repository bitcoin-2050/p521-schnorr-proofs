# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Tests of tools/check_proofs.py.

The tests that change an instruction of the code and expect the proof to fail need Lean, Rocq and
clightgen in the PATH, and the folder of the C library:

    P521_LIBRARY=../p521-schnorr python3 -m unittest discover tests
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

PROOFS_FOLDER = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PROOFS_FOLDER / "tools"))

import call_forms  # noqa: E402  (the folder is added to the path just above)
import check_proofs  # noqa: E402
import ndjson_to_text_export  # noqa: E402
import proved_pages  # noqa: E402
import statements as statement_records  # noqa: E402

LIBRARY_FOLDER = os.environ.get("P521_LIBRARY")
RUNNER = os.environ.get("P521_RUNNER", "").split()
NEEDS_THE_TOOLS = unittest.skipUnless(LIBRARY_FOLDER, "P521_LIBRARY is not set: Lean and Rocq are not called")
NEEDS_THE_LIBRARY = unittest.skipUnless(LIBRARY_FOLDER, "P521_LIBRARY is not set")
# Where Lake keeps the packages; a link to another folder works too.
LEAN_PACKAGES = Path(".lake") / "packages"
NOT_COPIED = shutil.ignore_patterns(".git", ".lake", "_build")


def replace_once(file, old_text, new_text):
    text = file.read_text()
    if text.count(old_text) != 1:
        raise AssertionError(f"{file.name}: {old_text!r} is there {text.count(old_text)} times")
    file.write_text(text.replace(old_text, new_text))


def follow_with_git(folder):
    """Makes the folder a repository that follows every file it has now."""
    for command in (["init", "--quiet"], ["add", "--all"]):
        subprocess.run(["git", *command], cwd=folder, check=True)


class DigestTests(unittest.TestCase):
    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.folder = Path(temporary_folder.name)
        self.source = self.folder / "field.rs"
        self.source.write_text("fn add() {}\n")
        self.digests = self.folder / "digests"
        digest = hashlib.sha256(self.source.read_bytes()).hexdigest()
        self.digests.write_text(f"{digest}  field.rs\n")

    def test_passing_the_recorded_source_is_accepted(self):
        check_proofs.check_digests(self.digests, self.folder)

    def test_breaking_a_changed_source_is_refused(self):
        self.source.write_text("fn add() { }\n")
        with self.assertRaisesRegex(check_proofs.CheckError, "field.rs: changed since its translation"):
            check_proofs.check_digests(self.digests, self.folder)

    def test_breaking_an_empty_list_of_digests_is_refused(self):
        self.digests.write_text("")
        with self.assertRaisesRegex(check_proofs.CheckError, "no digest"):
            check_proofs.check_digests(self.digests, self.folder)


class GitTests(unittest.TestCase):
    """A proof that only its author has proves nothing to anyone else."""

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.folder = Path(temporary_folder.name).resolve()
        self.proof = self.folder / "Followed.lean"
        self.proof.write_text("theorem one : True := trivial\n")

    def test_passing_a_file_followed_by_git_is_accepted(self):
        follow_with_git(self.folder)
        check_proofs.check_git_follows(self.folder, [self.proof])

    def test_breaking_a_file_not_followed_by_git_is_refused(self):
        follow_with_git(self.folder)
        forgotten_file = self.folder / "Forgotten.lean"
        forgotten_file.write_text("theorem two : True := trivial\n")
        with self.assertRaisesRegex(check_proofs.CheckError, "^not followed by Git: Forgotten.lean$"):
            check_proofs.check_git_follows(self.folder, [self.proof, forgotten_file])

    def test_breaking_a_folder_that_is_not_a_clone_is_refused(self):
        with self.assertRaisesRegex(check_proofs.CheckError, "is not a clone"):
            check_proofs.check_git_follows(self.folder, [self.proof])

    def test_neutral_a_file_that_no_proof_reads_does_not_count(self):
        follow_with_git(self.folder)
        (self.folder / "notes.txt").write_text("mine\n")
        check_proofs.check_git_follows(self.folder, [self.proof])

    def test_derived_every_kind_of_file_is_looked_at(self):
        files = check_proofs.files_of_the_proofs(PROOFS_FOLDER)
        names = {str(file.relative_to(PROOFS_FOLDER)) for file in files}
        self.assertLessEqual({
            "theorems.json", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "c/proofs/Specs.v",
            "c/translated-sources.sha256", "c/units/library.c", "rust/translated-sources.sha256",
            "rust/P521SchnorrRust/Translation/Funs.lean", "specification/P521Schnorr/Arithmetic.lean",
            "statements/c.txt", "statements/defining-files.sha256", "statements/rust.txt", "tools/check_proofs.py",
            "tools/statements.lean",
        }, names)


class StatementTests(unittest.TestCase):
    """The name of a theorem is nothing: what it says is what counts."""

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.folder = Path(temporary_folder.name).resolve() / "proofs"
        self.build_folder = Path(temporary_folder.name).resolve() / "build"
        self.build_folder.mkdir()
        shutil.copytree(PROOFS_FOLDER, self.folder, ignore=NOT_COPIED)
        self.theorems = check_proofs.read_theorems(self.folder)

    def recorded(self, language):
        return (self.folder / "statements" / f"{language}.txt").read_text()

    def check(self, language, printed_statements):
        output = f"Warning: a hint\nSTATEMENTS\n{printed_statements}END OF STATEMENTS\na last word\n"
        statement_records.check_statements(self.folder, language, output, self.build_folder)

    def without_the_digest_of(self, name):
        digests_file = self.folder / "statements" / "defining-files.sha256"
        lines = digests_file.read_text().splitlines(keepends=True)
        kept_lines = [line for line in lines if name not in line]
        self.assertEqual(len(kept_lines), len(lines) - 1)
        digests_file.write_text("".join(kept_lines))

    def test_passing_the_recorded_statements_are_accepted(self):
        check_proofs.check_defining_files(self.folder)
        statement_records.check_rocq_words(self.recorded("c"), self.with_the_joining_theorem())
        for language in ("rust", "c"):
            self.check(language, self.recorded(language))

    def test_breaking_a_weaker_statement_under_the_same_name_is_refused(self):
        weaker_statements = self.recorded("rust").replace("IsFieldProduct", "IsFieldSum")
        self.assertNotEqual(weaker_statements, self.recorded("rust"))
        with self.assertRaisesRegex(statement_records.StatementError, "do not say what rust.txt records"):
            self.check("rust", weaker_statements)
        self.assertEqual((self.build_folder / "statements-rust.txt").read_text(), weaker_statements)

    def test_breaking_a_theorem_that_is_not_recorded_is_refused(self):
        one_more = self.recorded("c") + "FieldMul.another\n     : True\n"
        with self.assertRaisesRegex(statement_records.StatementError, "do not say what c.txt records"):
            self.check("c", one_more)

    def test_breaking_a_changed_defining_file_is_refused(self):
        digests = (self.folder / "statements" / "defining-files.sha256").read_text()
        for name in [line.split()[1] for line in digests.splitlines()]:
            with self.subTest(file=name):
                original_text = (self.folder / name).read_text()
                (self.folder / name).write_text(original_text + "\n")
                with self.assertRaisesRegex(check_proofs.CheckError, f"^{name}: changed since the statements"):
                    check_proofs.check_defining_files(self.folder)
                (self.folder / name).write_text(original_text)

    def test_breaking_a_defining_file_without_a_digest_is_refused(self):
        for name in ("specification/P521Schnorr/Arithmetic.lean", "c/proofs/Specs.v", "c/units/library.c"):
            with self.subTest(file=name):
                digests_file = self.folder / "statements" / "defining-files.sha256"
                original_text = digests_file.read_text()
                self.without_the_digest_of(name)
                with self.assertRaisesRegex(statement_records.StatementError, f"no digest of {name}$"):
                    check_proofs.check_defining_files(self.folder)
                digests_file.write_text(original_text)

    def test_breaking_a_file_imported_by_a_defining_one_is_refused_without_its_digest(self):
        for language, module, file in (("c", "CarryPass", "c/proofs/CarryPass.v"),
                                       ("rust", "P521SchnorrRust.Translation.Types", "Translation/Types.lean")):
            with self.subTest(file=file):
                shutil.copytree(PROOFS_FOLDER / "statements", self.folder / "statements", dirs_exist_ok=True)
                theorems = check_proofs.read_theorems(self.folder)
                theorems[language]["defined_in"].remove(module)
                self.without_the_digest_of(file)
                with self.assertRaisesRegex(statement_records.StatementError, f"no digest of .*{file}$"):
                    statement_records.check_defining_files(self.folder, theorems)

    def test_breaking_a_word_defined_among_the_proofs_is_refused(self):
        printed_statements = "Linking.every_function_keeps_its_promise\n     : holds Linking.some_functions\n"
        with self.assertRaisesRegex(statement_records.StatementError,
                                    "speaks of Linking.some_functions, and c/proofs/Linking.v is not recorded"):
            statement_records.check_rocq_words(printed_statements, self.with_the_joining_theorem())

    def test_breaking_an_answer_without_both_marks_is_refused(self):
        for output in ("Warning: nothing\n", "STATEMENTS\none : True\n", "one : True\nEND OF STATEMENTS\n"):
            with self.assertRaisesRegex(statement_records.StatementError, "^the statements were not printed, or not"):
                statement_records.between_the_marks(output)

    def test_neutral_what_is_printed_around_the_statements_does_not_count(self):
        output = "Warning: a hint\nSTATEMENTS\none : True\nEND OF STATEMENTS\nguard: nothing was killed\n"
        self.assertEqual(statement_records.between_the_marks(output), "one : True\n")

    def test_inverse_a_file_is_found_from_its_module_and_its_imports_are_read_back(self):
        funs_file = statement_records.module_file("P521SchnorrRust.Translation.Funs")
        self.assertEqual(funs_file, "rust/P521SchnorrRust/Translation/Funs.lean")
        self.assertEqual(statement_records.imported_modules(PROOFS_FOLDER / funs_file),
                         ["P521SchnorrRust.Translation.Types", "P521SchnorrRust.Translation.FunsExternal"])
        specs_file = statement_records.module_file("Specs")
        self.assertEqual(specs_file, "c/proofs/Specs.v")
        self.assertEqual(statement_records.imported_modules(PROOFS_FOLDER / specs_file),
                         ["Specification", "CarryPass", "ColumnCarry", "ProductValues", "Program", "Operands",
                          "WordPlacement", "CanonicalValues", "SquareValues", "SpecificationShake", "SpongeBytes",
                          "KeccakValues", "PointMemory", "PointSpecs", "EncodingSpecs", "ScalarSpecs", "ArrayParts",
                          "ScalarArithmeticSpecs", "MultiplicationSpecs", "PublicKeySpecs", "VerifySpecs",
                          "MemoryValues"])
        link_file = statement_records.module_file("SamePoints")
        self.assertEqual(link_file, "c/import/SamePoints.v")
        self.assertEqual(statement_records.imported_modules(PROOFS_FOLDER / link_file),
                         ["Specification", "PointFormulas", "ImportSpecification", "SameNumbers"])

    def test_derived_every_theorem_has_its_statement_recorded(self):
        for statement in self.theorems["rust"]["theorems"]:
            self.assertIn(f"theorem {statement['theorem']} :\n", self.recorded("rust"))
        for statement in self.with_the_joining_theorem()["theorems"]:
            self.assertIn(f"{statement['theorem']}\n     : ", self.recorded("c"))

    def with_the_joining_theorem(self):
        statements = self.theorems["c"]
        return {**statements, "theorems": [*statements["theorems"], *check_proofs.joining_theorems(statements)]}


class TextTests(unittest.TestCase):
    def test_passing_a_closed_proof_is_accepted(self):
        self.assertEqual(check_proofs.words_left_open("theorem one : 1 = 1 := rfl", "lean"), [])
        self.assertEqual(check_proofs.words_left_open("Proof. reflexivity. Qed.", "rocq"), [])

    def test_breaking_every_word_that_leaves_a_proof_open_is_found(self):
        for word in check_proofs.LEAN_LEFT_OPEN:
            self.assertEqual(check_proofs.words_left_open(f"theorem one := by {word} ", "lean"), [word])
        for word in check_proofs.ROCQ_LEFT_OPEN:
            self.assertEqual(check_proofs.words_left_open(f"Proof. {word}.", "rocq"), [word])

    def test_breaking_a_word_after_a_nested_comment_is_found(self):
        self.assertEqual(check_proofs.words_left_open("/- a /- b -/ c -/ sorry", "lean"), ["sorry"])
        self.assertEqual(check_proofs.words_left_open("(* a (* b *) c *) Admitted.", "rocq"), ["Admitted"])

    def test_neutral_a_word_in_a_comment_or_a_string_does_not_count(self):
        self.assertEqual(check_proofs.words_left_open('-- sorry\n/- axiom -/ "admit"', "lean"), [])
        self.assertEqual(check_proofs.words_left_open('(* Admitted *) "Axiom"', "rocq"), [])

    def test_neutral_a_longer_name_does_not_count(self):
        self.assertEqual(check_proofs.words_left_open("theorem axiom_free := no_sorry", "lean"), [])

    def test_breaking_no_file_at_all_is_refused(self):
        with self.assertRaisesRegex(check_proofs.CheckError, "no lean file"):
            check_proofs.check_texts([], "lean")


class AxiomTests(unittest.TestCase):
    LEAN_ANSWER = "'Field.add' depends on axioms: [propext,\n Quot.sound]\n"
    ROCQ_ANSWER = (
        "BEGIN Field.add\nAxioms:\nLib.classic : forall P : Prop,\n  P \\/ ~ P\nLib.ext\n  : True\nEND Field.add\n"
    )

    def test_passing_the_axioms_are_read(self):
        self.assertEqual(check_proofs.lean_axioms(self.LEAN_ANSWER, "Field.add"), ["propext", "Quot.sound"])
        self.assertEqual(check_proofs.rocq_axioms(self.ROCQ_ANSWER, "Field.add"), ["Lib.classic", "Lib.ext"])

    def test_passing_a_theorem_without_axioms_is_read(self):
        lean_answer = "'Field.add' does not depend on any axioms\n"
        rocq_answer = "BEGIN Field.add\nClosed under the global context\nEND Field.add\n"
        self.assertEqual(check_proofs.lean_axioms(lean_answer, "Field.add"), [])
        self.assertEqual(check_proofs.rocq_axioms(rocq_answer, "Field.add"), [])

    def test_breaking_a_theorem_without_an_answer_is_refused(self):
        for read_axioms, answer in (
            (check_proofs.lean_axioms, self.LEAN_ANSWER),
            (check_proofs.rocq_axioms, self.ROCQ_ANSWER),
        ):
            with self.assertRaisesRegex(check_proofs.CheckError, "Field.mul: no answer"):
                read_axioms(answer, "Field.mul")

    def test_breaking_an_axiom_out_of_the_list_is_refused(self):
        with self.assertRaisesRegex(check_proofs.CheckError, "Field.add: rests on sorryAx"):
            check_proofs.check_axioms("Field.add", ["propext", "sorryAx"], ["propext"])


class CommandTests(unittest.TestCase):
    def test_passing_the_output_of_a_command_is_given_back(self):
        self.assertEqual(check_proofs.run(["echo", "proved"], PROOFS_FOLDER), "proved\n")

    def test_breaking_a_command_stopped_by_a_signal_is_refused_with_its_name(self):
        with self.assertRaisesRegex(check_proofs.CheckError, "stopped by SIGSEGV"):
            check_proofs.run(["sh", "-c", "kill -SEGV $$"], PROOFS_FOLDER)

    def test_derived_a_command_killed_for_want_of_memory_says_how_much_it_needs(self):
        with self.assertRaisesRegex(check_proofs.CheckError, "stopped by SIGKILL.*the proofs need 8 GB"):
            check_proofs.run(["sh", "-c", "kill -KILL $$"], PROOFS_FOLDER)

    def test_derived_rocq_is_given_the_deepest_stack_that_the_system_allows(self):
        deepest_stack = check_proofs.run(["sh", "-c", "ulimit -H -s"], PROOFS_FOLDER)
        given_stack = check_proofs.run([*check_proofs.DEEPEST_STACK, "sh", "-c", "ulimit -s"], PROOFS_FOLDER)
        self.assertEqual(given_stack, deepest_stack)

    def test_inverse_the_arguments_reach_the_command_as_they_are(self):
        arguments = ["two words", "$HOME", "-s"]
        answer = check_proofs.run([*check_proofs.DEEPEST_STACK, "printf", "[%s]", *arguments], PROOFS_FOLDER)
        self.assertEqual(answer, "[two words][$HOME][-s]")


class ExportedTextTests(unittest.TestCase):
    """The text that Rocq reads is the one that Lean exports."""

    # The name `Export`, then a definition of that name: Prop, of type Type.
    RECORDS = ('{"meta":{"exporter":{"name":"leanexport","version":"4.36.0"},"format":{"version":"3.1.0"}}}',
               '{"in":1,"str":{"pre":0,"str":"Export"}}')

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.folder = Path(temporary_folder.name)
        (self.folder / check_proofs.EXPORTED_TEXT).parent.mkdir(parents=True)
        self.write(self.RECORDS)
        self.record(self.RECORDS)
        # A command that prints the records, whatever it is asked: it stands for Lake and Lean.
        self.exporter = [sys.executable, "-c", "print(open('exported.ndjson').read())"]

    def write(self, records):
        (self.folder / "exported.ndjson").write_text("\n".join(["guard: 3 GB at most", *records, ""]))

    def record(self, records):
        text = "\n".join([*ndjson_to_text_export.convert(records), ""])
        (self.folder / check_proofs.EXPORTED_TEXT).write_text(text)

    def test_passing_the_recorded_export_is_accepted(self):
        check_proofs.check_exported_text(self.folder, self.exporter)

    def test_breaking_another_export_is_refused(self):
        self.write([self.RECORDS[0], self.RECORDS[1].replace("Export", "Other")])
        with self.assertRaisesRegex(check_proofs.CheckError, "^c/import/specification.txt: not what Lean exports"):
            check_proofs.check_exported_text(self.folder, self.exporter)

    def test_breaking_a_changed_recorded_text_is_refused(self):
        replace_once(self.folder / check_proofs.EXPORTED_TEXT, "Export", "Other")
        with self.assertRaisesRegex(check_proofs.CheckError, "^c/import/specification.txt: not what Lean exports"):
            check_proofs.check_exported_text(self.folder, self.exporter)


class CallFormTests(unittest.TestCase):
    """The calls of the library are the ones that the theorems cover."""

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.library_folder = Path(temporary_folder.name)
        (self.library_folder / "src").mkdir()
        c_proofs = PROOFS_FOLDER / "c" / "proofs"
        self.operands_text = (c_proofs / "Operands.v").read_text()
        self.specs_text = "\n".join(file.read_text() for file in sorted(c_proofs.glob("*Specs.v")))

    def check(self, source, operands_text=None):
        (self.library_folder / "src" / "field.h").write_text(source)
        return call_forms.check_call_forms(self.library_folder, operands_text or self.operands_text, self.specs_text)

    def test_passing_the_five_placements_are_told_apart(self):
        for arguments, placement in (
            ("&x, &y, &z", "all_apart"),
            ("&x, &y, &y", "left_is_right"),
            ("&x, &x, &y", "result_is_left"),
            ("&x, &y, &x", "result_is_right"),
            ("&x, &x, &x", "all_the_same"),
            ("&t[f(a, b)].x,\n    &t[f(a, b)].x, y", "result_is_left"),
        ):
            counts = self.check(f"p521_field_mul({arguments});")
            self.assertEqual(counts["p521_field_mul"], {placement: 1})

    def test_passing_a_result_in_place_is_told_from_one_apart(self):
        self.assertEqual(self.check("p521_field_square(&x, &x);")["p521_field_square"], {"in_place": 1})
        self.assertEqual(self.check("p521_field_square(&x, &y);")["p521_field_square"], {"operand_apart": 1})

    def test_passing_the_sums_of_points_are_placed_as_the_elements_are(self):
        counts = self.check("p521_jacobian_add_checked(&sum->point, &sum->point, term);\n"
                            "p521_jacobian_double(&twice, &table[0]);\np521_field_copy(&x, &x);")
        self.assertEqual(counts["p521_jacobian_add_checked"], {"result_is_left": 1})
        self.assertEqual(counts["p521_jacobian_double"], {"operand_apart": 1})
        self.assertEqual(counts["p521_field_copy"], {"in_place": 1})

    def test_passing_the_scalars_are_placed_as_the_elements_are(self):
        counts = self.check("p521_scalar_mul(&power, &power, &power);\np521_scalar_negate(&minus_own, &minus_own);\n"
                            "p521_scalar_select(&odd, is_even, &negated, scalar);")
        self.assertEqual(counts["p521_scalar_mul"], {"all_the_same": 1})
        self.assertEqual(counts["p521_scalar_negate"], {"in_place": 1})
        self.assertEqual(counts["p521_scalar_select"], {"apart": 1})

    def test_breaking_a_choice_of_scalars_over_one_of_them_is_refused(self):
        with self.assertRaisesRegex(call_forms.CallError,
                                    "field.h:1: p521_scalar_select is called with result_is_an_operand"):
            self.check("p521_scalar_select(&x, mask, &y, &x);")

    def test_breaking_a_sum_of_points_that_no_theorem_covers_is_refused(self):
        without_one = self.operands_text.replace("| result_is_right (left_share : share)", "", 1)
        with self.assertRaisesRegex(call_forms.CallError,
                                    "field.h:1: p521_jacobian_add_unchecked is called with result_is_right"):
            self.check("p521_jacobian_add_unchecked(&sum, &term, &sum);", without_one)

    def test_breaking_a_result_over_an_operand_that_must_be_apart_is_refused(self):
        with self.assertRaisesRegex(call_forms.CallError,
                                    "field.h:1: p521_field_sqrt is called with result_is_an_operand"):
            self.check("p521_field_sqrt(&x, &x);")

    def test_inverse_the_choice_is_placed_by_its_two_elements_and_not_its_mask(self):
        counts = self.check("p521_field_select(&x, mask, &y, &x);")
        self.assertEqual(counts["p521_field_select"], {"result_is_right": 1})

    def test_breaking_a_call_that_no_theorem_covers_is_refused(self):
        without_one = self.operands_text.replace("| result_is_right (left_share : share)", "", 1)
        with self.assertRaisesRegex(call_forms.CallError, "field.h:2: p521_field_mul is called with result_is_right"):
            self.check("\np521_field_mul(&x, &y, &x);", without_one)

    def test_breaking_a_promise_without_a_placement_is_refused(self):
        promise = "DECLARE _p521_field_add\n  WITH"
        self.specs_text = self.specs_text.replace(f"{promise} layout : placement,", promise, 1)
        with self.assertRaisesRegex(call_forms.CallError, "p521_field_add: its promise does not take a placement"):
            self.check("p521_field_add(&x, &y, &z);")

    def test_breaking_a_function_passed_as_a_value_is_refused(self):
        with self.assertRaisesRegex(call_forms.CallError, "line 1: p521_field_mul is used without being called"):
            self.check("operation = p521_field_mul;")

    def test_neutral_a_name_that_is_thrown_away_is_not_a_call(self):
        self.assertEqual(self.check("(void)p521_field_mul;"), self.check(""))

    def test_neutral_a_definition_a_comment_and_a_longer_name_are_not_calls(self):
        counts = self.check(
            "static void p521_field_mul(p521_field_element *product, const p521_field_element *left,\n"
            "                           const p521_field_element *right) {}\n"
            "/* p521_field_mul(&x, &x, &y); */\np521_field_mul_small(&x, &x, 3u);\n")
        self.assertEqual(counts["p521_field_mul"], {})

    def test_derived_the_theorems_know_the_five_placements_and_no_other(self):
        self.assertEqual(call_forms.proved_placements(self.operands_text), set(call_forms.PLACEMENTS.values()))

@NEEDS_THE_LIBRARY
class PagesOfTheLibraryTests(unittest.TestCase):
    """What the pages say of the C library, read in its source."""

    def setUp(self):
        c_proofs = PROOFS_FOLDER / "c" / "proofs"
        self.operands_text = (c_proofs / "Operands.v").read_text()
        self.specs_text = "\n".join(file.read_text() for file in sorted(c_proofs.glob("*Specs.v")))

    def test_derived_every_call_of_the_library_is_covered(self):
        counts = call_forms.check_call_forms(Path(LIBRARY_FOLDER), self.operands_text, self.specs_text)
        for function, placements in counts.items():
            sources = (Path(LIBRARY_FOLDER) / "src").rglob("*.[ch]")
            words = sum(len(re.findall(rf"\b{function}\(", call_forms.without_comments(file.read_text())))
                        for file in sources)
            # Every place where the name stands is a call, except the definition.
            self.assertEqual(sum(placements.values()), words - 1, function)

    def test_derived_the_pages_count_the_calls_as_they_are(self):
        counts = call_forms.check_call_forms(Path(LIBRARY_FOLDER), self.operands_text, self.specs_text)
        placed_counts = [placements for function, placements in counts.items()
                         if function not in call_forms.APART_FUNCTIONS]
        total = sum(sum(placements.values()) for placements in placed_counts)
        over_an_operand = sum(count for placements in placed_counts for placement, count in placements.items()
                              if placement not in ("all_apart", "left_is_right", "operand_apart"))
        page = (PROOFS_FOLDER / "proved" / "1-numbers-modulo-p.md").read_text()
        sentence = f"of its {total} calls to these functions, {over_an_operand} write over an operand"
        self.assertIn(sentence, page)

    # "Every function" of src/point.h, src/encoding.h, src/scalar.h, src/verify_multiply.h and src/verify.h is said in
    # the pages.
    def test_derived_every_function_of_the_headers_said_whole_in_c_has_its_theorem(self):
        theorems = check_proofs.read_theorems(PROOFS_FOLDER)["c"]["theorems"]
        for source in ("src/point.h", "src/encoding.h", "src/scalar.h", "src/verify_multiply.h", "src/verify.h"):
            code = call_forms.without_comments((Path(LIBRARY_FOLDER) / source).read_text())
            functions = set(re.findall(r"^static [^;{=]*?\b(p521_\w+)\(", code, re.MULTILINE))
            proved_functions = {statement["function"] for statement in theorems if statement["source"] == source}
            self.assertEqual(functions, proved_functions, source)


class RepositoryTests(unittest.TestCase):
    def test_derived_the_pages_name_every_theorem_and_every_axiom(self):
        # The full name of a theorem is read in the file that its link leads to.
        listed_theorems = [theorem for page in proved_pages.pages_in_order(PROOFS_FOLDER)
                           for theorem in proved_pages.theorems_of_page(PROOFS_FOLDER, page)]
        assumptions = (PROOFS_FOLDER / "ASSUMPTIONS.md").read_text()
        for language in check_proofs.read_theorems(PROOFS_FOLDER).values():
            for statement in language["theorems"]:
                self.assertEqual(listed_theorems.count((statement["function"], statement["theorem"])), 1, statement)
            for axiom in language["allowed_axioms"]:
                self.assertIn(f"`{axiom}`", assumptions)
        for theorem in check_proofs.read_theorems(PROOFS_FOLDER)["c"]["joined_by"]:
            self.assertEqual(listed_theorems.count((None, theorem)), 1, theorem)

    # The checker compiles the proofs in the order of `theorems.json`, one after the other.
    def test_derived_every_rocq_proof_is_listed_after_those_that_it_imports(self):
        theorems = check_proofs.read_theorems(PROOFS_FOLDER)
        compiled_proofs = set()
        for proof in [*theorems["c"]["proofs"], *theorems["equality"]["proofs"]]:
            imported_proofs = statement_records.imported_modules(PROOFS_FOLDER / statement_records.module_file(proof))
            self.assertEqual(set(imported_proofs) - compiled_proofs, set(), proof)
            compiled_proofs.add(proof)

    # The lists of promises that `proved_specs` puts end to end, each with the list of its functions.
    PROMISE_LISTS = (("Specs", "proved_specs", "proved_functions"), ("PointSpecs", "point_specs", "point_functions"),
                     ("EncodingSpecs", "encoding_specs", "encoding_functions"),
                     ("ScalarSpecs", "scalar_specs", "scalar_functions"),
                     ("ScalarArithmeticSpecs", "arithmetic_specs", "arithmetic_functions"),
                     ("MultiplicationSpecs", "multiplication_specs", "multiplication_functions"),
                     ("PublicKeySpecs", "key_specs", "key_functions"),
                     ("VerifySpecs", "verify_specs", "verify_functions"))

    def test_derived_every_promise_of_the_c_has_its_theorem(self):
        promised_functions, listed_functions = [], []
        for module, promise_list, function_list in self.PROMISE_LISTS:
            text = (PROOFS_FOLDER / "c" / "proofs" / f"{module}.v").read_text()
            promises = text.split(f"Definition {promise_list} : funspecs :=")[1].split("]")[0]
            functions = text.split(f"Definition {function_list} : list (ident * Clight.fundef) :=")[1].split("]")[0]
            promised_functions += re.findall(r"(\w+)_spec\b", promises)
            listed_functions += re.findall(r"Ctypes\.Internal f_(\w+)\)", functions)
        theorems = check_proofs.read_theorems(PROOFS_FOLDER)["c"]["theorems"]
        self.assertEqual(set(promised_functions),
                         {statement["theorem"].split(".body_")[1] for statement in theorems})
        self.assertEqual(sorted(listed_functions), sorted(statement["function"] for statement in theorems))
        self.assertEqual(len(promised_functions), len(listed_functions))

    def test_derived_no_promise_is_left_out_of_the_list_of_all(self):
        specs_text = (PROOFS_FOLDER / "c" / "proofs" / "Specs.v").read_text()
        for _, promise_list, function_list in self.PROMISE_LISTS[1:]:
            self.assertEqual(specs_text.count(f"++ {promise_list}"), 1)
            self.assertEqual(specs_text.count(f"++ {function_list}"), 1)

    # "The whole field" is said in the pages: a function that is added must have its theorem.
    def test_derived_every_function_of_the_rust_field_has_its_theorem(self):
        translation = PROOFS_FOLDER / "rust" / "P521SchnorrRust" / "Translation" / "Funs.lean"
        translated_names = re.findall(r"^(?:@\[.*\] )?def field\.FieldElement\.(?:impl\.)?(\w+)(?![\w.])",
                                      translation.read_text(), re.MULTILINE)
        functions = {name for name in translated_names if not name.endswith("_loop")}
        theorems = check_proofs.read_theorems(PROOFS_FOLDER)["rust"]["theorems"]
        proved_functions = {statement["function"].removeprefix("FieldElement::") for statement in theorems
                            if statement["function"].startswith("FieldElement::")}
        # Not in the interface of the crate: the theorems of the functions that call them cover them.
        private_functions = {"take_limb", "finish_carry", "square_inlined", "from_sums", "from_trusted_bytes"}
        self.assertEqual(functions - private_functions, proved_functions)
        self.assertLessEqual(private_functions, functions)

    # "Every function of src/keccak.rs" is said in the pages as well.
    def test_derived_every_function_of_keccak_has_its_theorem(self):
        translation = PROOFS_FOLDER / "rust" / "P521SchnorrRust" / "Translation" / "Funs.lean"
        translated_names = re.findall(r"^(?:@\[.*\] )?def keccak\.((?:Shake256\.)?[a-z]\w*)(?![\w.])",
                                      translation.read_text(), re.MULTILINE)
        functions = {name.replace(".", "::") for name in translated_names if not re.search(r"_loop\d*$", name)}
        theorems = check_proofs.read_theorems(PROOFS_FOLDER)["rust"]["theorems"]
        proved_functions = {statement["function"] for statement in theorems if statement["source"] == "src/keccak.rs"}
        self.assertEqual(functions, proved_functions)
        self.assertIn("permute", functions)

    def test_derived_the_files_of_the_proofs_are_closed(self):
        lean_files = [*(PROOFS_FOLDER / "specification").rglob("*.lean")]
        lean_files += (PROOFS_FOLDER / "rust").rglob("*.lean")
        check_proofs.check_texts(lean_files, "lean")
        check_proofs.check_texts([*(PROOFS_FOLDER / "c" / "proofs").glob("*.v")], "rocq")
        check_proofs.check_texts([*(PROOFS_FOLDER / "c" / "import").glob("*.v")], "rocq")

    # Each function that Lean and Rocq both speak of has its theorem on both sides, and is exported.
    def test_derived_both_halves_of_the_link_speak_of_the_same_functions(self):
        theorems = check_proofs.read_theorems(PROOFS_FOLDER)
        in_lean = [statement["function"] for statement in theorems["rust"]["theorems"]
                   if statement["theorem"].startswith("P521Schnorr.Exported.")]
        in_rocq = [statement["function"] for statement in theorems["equality"]["theorems"]]
        self.assertEqual(sorted(in_lean), sorted(in_rocq))
        exported_text = (PROOFS_FOLDER / check_proofs.EXPORTED_TEXT).read_text()
        for function in in_rocq:
            self.assertRegex(exported_text, rf"(?m)^\d+ #NS \d+ {function}$")

    # The second checker starts from the modules of the list: a proof that none of them imports would be read once only.
    def test_derived_every_lean_proof_is_under_the_module_that_is_checked_twice(self):
        listed_modules = check_proofs.read_theorems(PROOFS_FOLDER)["rust"]["modules"]
        covered_modules, to_read = set(listed_modules), list(listed_modules)
        while to_read:
            for module in statement_records.imported_modules(PROOFS_FOLDER / statement_records.module_file(to_read.pop())):
                if module not in covered_modules:
                    covered_modules.add(module)
                    to_read.append(module)
        rust_folder = PROOFS_FOLDER / "rust"
        written_modules = {str(file.relative_to(rust_folder).with_suffix("")).replace(os.sep, ".")
                           for file in rust_folder.rglob("*.lean")}
        self.assertEqual(written_modules - covered_modules, set())

    # A clone must work on any machine.
    def test_neutral_the_packages_are_where_lake_puts_them_by_itself(self):
        self.assertNotIn("packagesDir", (PROOFS_FOLDER / "lakefile.toml").read_text())
        manifest = json.loads((PROOFS_FOLDER / "lake-manifest.json").read_text())
        self.assertEqual(manifest["packagesDir"], str(LEAN_PACKAGES))
        for package in manifest["packages"]:
            self.assertEqual(package["type"], "git", package["name"])


@NEEDS_THE_TOOLS
class ShakeSpecificationWithLeanTests(unittest.TestCase):
    """The specification of SHAKE256 is read by Lean and compared with another implementation of FIPS 202."""

    MESSAGE_LENGTHS = (0, 1, 135, 136, 137, 272, 300)
    OUTPUT_LENGTHS = (32, 136, 137, 300)

    def lean_outputs(self, questions):
        with tempfile.TemporaryDirectory() as folder:
            questions_file = Path(folder) / "Outputs.lean"
            questions_file.write_text("\n".join(["import P521Schnorr.Draft", "open P521Schnorr", *questions, ""]))
            output = check_proofs.run([*RUNNER, "lake", "env", "lean", questions_file], PROOFS_FOLDER)
        return re.findall(r"^\[([0-9, ]*)\]$", output, re.MULTILINE)

    def test_derived_shake256_of_the_specification_is_that_of_fips_202(self):
        cases = [(length, output_length) for length in self.MESSAGE_LENGTHS for output_length in self.OUTPUT_LENGTHS]
        questions = [f"#eval IO.println (toString (shake256 ((List.range {length}).map (· % 251)) {output_length}))"
                     for length, output_length in cases]
        answers = self.lean_outputs(questions)
        self.assertEqual(len(answers), len(cases))
        for (length, output_length), answer in zip(cases, answers):
            message = bytes(position % 251 for position in range(length))
            expected = list(hashlib.shake_256(message).digest(output_length))
            self.assertEqual([int(byte) for byte in answer.split(", ")], expected, (length, output_length))

    def test_derived_the_challenge_of_the_specification_frames_its_fields_as_the_draft_says(self):
        answers = self.lean_outputs(['#eval IO.println (toString (challengeBytes (List.replicate 66 2) '
                                     '(List.replicate 66 3) (asciiBytes "message")))'])
        framed = [b"libp521/v6", b"SHAKE256", b"schnorr/challenge"]
        fields = [bytes([2] * 66), bytes([3] * 66), b"message"]
        message = b"".join(len(field).to_bytes(8, "big") + field for field in framed)
        message += (32).to_bytes(8, "big")
        message += b"".join(len(field).to_bytes(8, "big") + field for field in fields)
        expected = list(hashlib.shake_256(message).digest(32))
        self.assertEqual([[int(byte) for byte in answer.split(", ")] for answer in answers], [expected])


@NEEDS_THE_TOOLS
class ShakeRocqTextWithRocqTests(unittest.TestCase):
    """The Rocq text of SHAKE256, which the C is proved against, is computed and compared with FIPS 202."""

    def rocq_outputs(self, questions):
        with tempfile.TemporaryDirectory() as folder:
            shutil.copy(PROOFS_FOLDER / "c" / "proofs" / "SpecificationShake.v", folder)
            check_proofs.run([*RUNNER, "coqc", "-Q", ".", "P521SchnorrC", "SpecificationShake.v"], folder)
            questions_file = Path(folder) / "Outputs.v"
            questions_file.write_text("\n".join([
                "From Stdlib Require Import List ZArith String.", "From P521SchnorrC Require Import SpecificationShake.",
                "Import ListNotations.", "Open Scope string_scope.", *questions, ""]))
            output = check_proofs.run([*RUNNER, "coqc", "-Q", ".", "P521SchnorrC", "Outputs.v"], folder)
        answers = re.findall(r"= \[([^\]]*)\]", output.replace("\n", " "))
        return [[int(byte.strip().removesuffix("%Z")) for byte in answer.split(";") if byte.strip()]
                for answer in answers]

    def test_derived_shake256_of_the_rocq_text_is_that_of_fips_202(self):
        cases = [(0, 32), (135, 40), (136, 136), (137, 300)]
        questions = [f"Eval vm_compute in shake256 (map (fun position => Z.of_nat (position mod 251)) (seq 0 {length}))"
                     f" {output_length}." for length, output_length in cases]
        answers = self.rocq_outputs(questions)
        self.assertEqual(len(answers), len(cases))
        for (length, output_length), answer in zip(cases, answers):
            message = bytes(position % 251 for position in range(length))
            self.assertEqual(answer, list(hashlib.shake_256(message).digest(output_length)), (length, output_length))

    def test_derived_the_challenge_of_the_rocq_text_is_that_of_the_lean_text(self):
        answers = self.rocq_outputs(['Eval vm_compute in challenge_bytes (repeat 2%Z 66) (repeat 3%Z 66) '
                                     '(ascii_bytes "message").'])
        framed = [b"libp521/v6", b"SHAKE256", b"schnorr/challenge"]
        fields = [bytes([2] * 66), bytes([3] * 66), b"message"]
        message = b"".join(len(field).to_bytes(8, "big") + field for field in framed) + (32).to_bytes(8, "big")
        message += b"".join(len(field).to_bytes(8, "big") + field for field in fields)
        self.assertEqual(answers, [list(hashlib.shake_256(message).digest(32))])


class CopiedProofs(unittest.TestCase):
    """A copy of the proofs, to change what they speak of: a proof that still passed once the code is wrong would prove
    nothing."""

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        folder = Path(temporary_folder.name).resolve()
        self.build_folder = folder / "build"
        self.build_folder.mkdir()
        self.proofs_folder = folder / "proofs"
        shutil.copytree(PROOFS_FOLDER, self.proofs_folder, ignore=NOT_COPIED)
        # The copy reads the packages of this repository: Lake downloads and compiles nothing.
        (self.proofs_folder / ".lake").mkdir()
        (self.proofs_folder / LEAN_PACKAGES).symlink_to((PROOFS_FOLDER / LEAN_PACKAGES).resolve())
        self.library_folder = folder / "library"
        for folder_name in ("src", "include"):
            shutil.copytree(Path(LIBRARY_FOLDER) / folder_name, self.library_folder / folder_name)


@NEEDS_THE_TOOLS
class ChangedCodeWithRocqTests(CopiedProofs):
    """Mistakes put in the C, or nothing: Rocq must refuse the first and accept the second."""

    def record_digests(self):
        """The digests of the changed sources: the proof itself must refuse them."""
        digests_file = self.proofs_folder / "c" / "translated-sources.sha256"
        names = [line.split()[1] for line in digests_file.read_text().splitlines()]
        lines = []
        for name in names:
            digest = hashlib.sha256((self.library_folder / name).read_bytes()).hexdigest()
            lines.append(f"{digest}  {name}\n")
        digests_file.write_text("".join(lines))

    def check_c(self):
        return check_proofs.check_c(self.proofs_folder, self.library_folder, self.build_folder, RUNNER)

    def modules_needed_by(self, proof):
        needed_modules, to_read = {proof}, [proof]
        while to_read:
            file = self.proofs_folder / statement_records.module_file(to_read.pop())
            new_modules = set(statement_records.imported_modules(file)) - needed_modules
            needed_modules |= new_modules
            to_read += new_modules
        return needed_modules

    def assert_the_c_is_refused_by(self, broken_proof, source, old_text, new_text):
        """Changes the C, and expects this proof to be the one that fails. The proofs that it does not rest on say
        nothing of the change: they are left out."""
        replace_once(self.library_folder / "src" / source, old_text, new_text)
        self.record_digests()
        theorems = check_proofs.read_theorems(self.proofs_folder)
        needed_modules = self.modules_needed_by(broken_proof)
        theorems["c"]["proofs"] = [proof for proof in theorems["c"]["proofs"] if proof in needed_modules]
        (self.proofs_folder / "theorems.json").write_text(json.dumps(theorems))
        with self.assertRaisesRegex(check_proofs.CheckError, rf"proofs/{broken_proof}\.v"):
            self.check_c()

    def test_inverse_a_wrong_shift_in_the_c_breaks_its_proof(self):
        self.assert_the_c_is_refused_by("FieldAdd", "limbs.h", "#define P521_TOP_LIMB_BITS 57u",
                                        "#define P521_TOP_LIMB_BITS 58u")

    def test_inverse_a_wrong_limb_in_the_c_breaks_its_proof(self):
        self.assert_the_c_is_refused_by("FieldMul", "field.h",
                                        "p521_uint128_add_product(&column, left_1, twice_right_8);",
                                        "p521_uint128_add_product(&column, left_1, twice_right_7);")

    def test_inverse_a_limb_doubled_only_once_in_the_square_of_the_c_breaks_its_proof(self):
        self.assert_the_c_is_refused_by("FieldSquare", "field.h",
                                        "p521_uint128_add_product(&column, four_limb_1, limb_8);",
                                        "p521_uint128_add_product(&column, twice_limb_1, limb_8);")

    def test_inverse_a_carry_shifted_one_bit_short_in_the_c_breaks_its_proof(self):
        self.assert_the_c_is_refused_by("Columns", "field.h", "p521_uint128_shift_right(carry, limb_bits);",
                                        "p521_uint128_shift_right(carry, limb_bits - 1u);")

    def test_inverse_a_loop_too_long_in_the_c_breaks_its_proof(self):
        self.assert_the_c_is_refused_by("FieldAdd", "field.h", "for (size_t i = 1; i < P521_TOP_LIMB; i++) {",
                                        "for (size_t i = 1; i <= P521_LIMB_COUNT; i++) {")

    def test_inverse_too_small_a_multiple_of_p_in_the_difference_breaks_its_proof(self):
        self.assert_the_c_is_refused_by("FieldLinear", "field.h", "#define P521_FOUR_P_LIMB (4u * P521_LIMB_MASK)",
                                        "#define P521_FOUR_P_LIMB (2u * P521_LIMB_MASK)")

    def test_inverse_one_carry_too_few_in_the_canonical_form_breaks_its_proof(self):
        self.assert_the_c_is_refused_by("CanonicalForm", "field.h",
                                        "    p521_field_ripple_carry(canonical);\n"
                                        "    p521_field_ripple_carry(canonical);\n",
                                        "    p521_field_ripple_carry(canonical);\n")

    def test_inverse_a_wrong_rotation_in_theta_breaks_its_proof_in_c(self):
        self.assert_the_c_is_refused_by("Keccak", "keccak.h", "p521_rotate_left(right, 1u)",
                                        "p521_rotate_left(right, 2u)")

    def test_inverse_a_wrong_padding_byte_breaks_the_proof_of_shake256_in_c(self):
        self.assert_the_c_is_refused_by("Sponge", "keccak.h", "#define P521_SHAKE_PADDING_FIRST_BYTE 0x1fu",
                                        "#define P521_SHAKE_PADDING_FIRST_BYTE 0x1eu")

    def test_inverse_a_wrong_round_constant_breaks_the_proof_of_the_constants_in_c(self):
        self.assert_the_c_is_refused_by("Constants", "keccak.h", "UINT64_C(0x0000000000008082)",
                                        "UINT64_C(0x0000000000008083)")

    def test_inverse_another_profile_of_the_draft_breaks_the_proof_of_the_constants_in_c(self):
        self.assert_the_c_is_refused_by("Constants", "draft.h", 'P521_SPAN_OF_LITERAL("libp521/v6")',
                                        'P521_SPAN_OF_LITERAL("libp521/v7")')

    # Only a first byte of 0 would pass: the scalars with bit 520 set would be refused.
    def test_inverse_a_wrong_shift_of_the_first_byte_breaks_the_proof_of_reading_s_in_c(self):
        self.assert_the_c_is_refused_by("ScalarReading", "scalar.h", "#define P521_FIRST_BYTE_EXTRA_BITS_SHIFT 1u",
                                        "#define P521_FIRST_BYTE_EXTRA_BITS_SHIFT 0u")

    # A window worth half of its range would stay positive, and even: other digits than those of the algorithm.
    def test_inverse_a_wrong_comparison_in_the_signed_digits_breaks_their_proof_in_c(self):
        self.assert_the_c_is_refused_by("WnafDigits", "wnaf.h", "if (digit >= half_range) {",
                                        "if (digit > half_range) {")

    # The bit 0x40 of the first byte would no longer be looked at: a signature that the draft refuses would be read.
    def test_inverse_a_reserved_bit_left_out_breaks_the_proof_of_the_verification_in_c(self):
        self.assert_the_c_is_refused_by("Verify", "encoding.h", "#define P521_SIGNATURE_RESERVED_BITS 0x7cu",
                                        "#define P521_SIGNATURE_RESERVED_BITS 0x3cu")

    # Two folds leave a number that can be twice n or more: one subtraction no longer reduces it.
    def test_inverse_a_fold_too_few_breaks_the_proof_of_the_reduction_modulo_n(self):
        self.assert_the_c_is_refused_by("ScalarProduct", "scalar.h", "#define P521_FOLD_COUNT 3u",
                                        "#define P521_FOLD_COUNT 2u")

    # The opposite of zero would be n, which is not reduced.
    def test_inverse_an_opposite_of_zero_left_at_n_breaks_its_proof(self):
        self.assert_the_c_is_refused_by("ScalarArithmetic", "scalar.h",
                                        "is_zero, P521_SCALAR_ZERO.limbs, negated->limbs",
                                        "is_zero, negated->limbs, negated->limbs")

    # Right as long as the result is another point, wrong when it is the point itself: Z is read again below.
    def test_inverse_a_double_written_before_its_point_is_read_breaks_its_proof(self):
        gamma = "    p521_field_element y_squared; /* gamma */\n"
        self.assert_the_c_is_refused_by("PointDouble", "point.h", gamma,
                                        f"    p521_field_copy(&doubled->z_denominator, &z_squared);\n{gamma}")

    def test_inverse_a_wrong_factor_in_a_sum_of_points_breaks_its_proof(self):
        self.assert_the_c_is_refused_by("PointAddition", "point.h",
                                        "p521_field_mul_small(&terms.four_gap_squared, &gap_squared, 4u);",
                                        "p521_field_mul_small(&terms.four_gap_squared, &gap_squared, 2u);")

    def test_inverse_a_reserved_bit_let_through_breaks_the_proof_of_the_encodings_in_c(self):
        self.assert_the_c_is_refused_by("Encoding", "encoding.h", "#define P521_POINT_RESERVED_BITS 0x7eu",
                                        "#define P521_POINT_RESERVED_BITS 0x7cu")

    def test_inverse_another_coefficient_of_the_curve_breaks_the_proof_of_its_constants_in_c(self):
        self.assert_the_c_is_refused_by("PointConstants", "curve.h", "UINT64_C(0x051953eb9618e1c)",
                                        "UINT64_C(0x051953eb9618e1d)")

    # The ninth of the 520 points, one bit away from 17G.
    def test_inverse_a_wrong_bit_in_a_table_breaks_the_proof_of_the_tables_in_c(self):
        self.assert_the_c_is_refused_by("TableConstants", "precomputed_tables.h", "UINT64_C(0x2f817a853110ae0)",
                                        "UINT64_C(0x2f817a853110ae1)")

    def test_inverse_a_digit_that_asks_for_the_multiple_after_its_own_breaks_the_proof_of_its_place_in_c(self):
        self.assert_the_c_is_refused_by("RunningSums", "verify_multiply.h", "return (size_t)(absolute / 2);",
                                        "return (size_t)(absolute / 2 + 1);")

    def test_inverse_every_multiple_made_from_the_first_one_breaks_the_proof_of_the_odd_multiples_in_c(self):
        self.assert_the_c_is_refused_by("OddMultiples", "verify_multiply.h", "(&table[i], &table[i - 1u], &twice)",
                                        "(&table[i], &table[0], &twice)")

    def test_inverse_the_windows_of_the_chunks_exchanged_break_the_proof_of_the_plan_in_c(self):
        self.assert_the_c_is_refused_by("MultiplicationPlan", "verify_multiply.h",
                                        "is_top_chunk ? P521_TOP_CHUNK_WINDOW : P521_FULL_CHUNK_WINDOW",
                                        "is_top_chunk ? P521_FULL_CHUNK_WINDOW : P521_TOP_CHUNK_WINDOW")

    # Right for every signature but those that meet a sum that the short formulas cannot do.
    def test_inverse_a_second_run_with_the_short_formulas_breaks_the_proof_of_the_multiplication_in_c(self):
        self.assert_the_c_is_refused_by("MultiplicationRun", "verify_multiply.h",
                                        "p521_plan_run(result, &plan, P521_ADDITION_CHECKED);",
                                        "p521_plan_run(result, &plan, P521_ADDITION_UNCHECKED);")

    def test_neutral_the_copy_without_a_change_is_proved(self):
        proved_functions = [statement["function"] for statement, _ in self.check_c()]
        statements = json.loads((PROOFS_FOLDER / "theorems.json").read_text())["c"]
        expected_functions = [statement["function"] for statement in statements["theorems"]]
        joining_functions = [statement["function"] for statement in check_proofs.joining_theorems(statements)]
        self.assertEqual(proved_functions, [*expected_functions, *joining_functions])


@NEEDS_THE_TOOLS
class ChangedCodeWithLeanTests(CopiedProofs):
    """Mistakes put in the translation of the Rust, and in the text that Rocq reads."""

    def test_inverse_a_chunk_left_out_of_the_exported_multiplication_breaks_its_proof_in_lean(self):
        replace_once(self.proofs_folder / "specification" / "P521Schnorr" / "ExportProduct.lean",
                     "middleDigits := digitsOf 10 (chunkOf generatorScalar 1)",
                     "middleDigits := digitsOf 10 (chunkOf generatorScalar 0)")
        with self.assertRaisesRegex(check_proofs.CheckError, "error: .*ExportedProduct"):
            check_proofs.run([*RUNNER, "lake", "build", "P521SchnorrRust.ExportedProduct"], self.proofs_folder)

    def test_inverse_a_wrong_offset_in_the_exported_hash_breaks_its_proof_in_lean(self):
        replace_once(self.proofs_folder / "specification" / "P521Schnorr" / "ExportHash.lean", "[0, 1, 62, 28, 27,",
                     "[0, 1, 61, 28, 27,")
        with self.assertRaisesRegex(check_proofs.CheckError, "error: .*ExportedHash"):
            check_proofs.run([*RUNNER, "lake", "build", "P521SchnorrRust.ExportedHash"], self.proofs_folder)

    def check_changed_rust(self, old_text, new_text, broken_proof):
        """Changes the translation of the Rust, and expects this proof to be the one that fails."""
        translation = self.proofs_folder / "rust" / "P521SchnorrRust" / "Translation" / "Funs.lean"
        replace_once(translation, old_text, new_text)
        with self.assertRaisesRegex(check_proofs.CheckError, f"error: .*{broken_proof}"):
            check_proofs.run([*RUNNER, "lake", "build"], self.proofs_folder)

    def test_inverse_a_wrong_limb_in_the_rust_breaks_its_proof(self):
        self.check_changed_rust("limb_layout.wide_product left_1 twice_right_8",
                                "limb_layout.wide_product left_1 twice_right_7", "FieldMul.lean")

    def test_inverse_a_limb_doubled_only_once_in_the_square_of_the_rust_breaks_its_proof(self):
        self.check_changed_rust("limb_layout.wide_product four_times_1 limb_8",
                                "limb_layout.wide_product twice_1 limb_8", "FieldSquare.lean")

    def test_inverse_a_squaring_too_many_in_the_inverse_breaks_its_proof(self):
        self.check_changed_rust("let fe5 ← field.FieldElement.square_repeatedly all_ones 2#u32",
                                "let fe5 ← field.FieldElement.square_repeatedly all_ones 3#u32", "FieldPower.lean")

    def test_inverse_a_wrong_rotation_in_rho_breaks_its_proof(self):
        self.check_changed_rust("0#u32, 1#u32, 62#u32,", "0#u32, 2#u32, 62#u32,", "Keccak.lean")

    def test_inverse_two_neighbours_exchanged_in_chi_break_its_proof(self):
        self.check_changed_rust("let i7 ← lift (~~~ next)", "let i7 ← lift (~~~ after_next)", "Keccak.lean")

    def test_inverse_eight_bytes_read_in_the_other_order_break_the_proof_of_the_sponge(self):
        self.check_changed_rust("ok (core.num.U64.from_le_bytes", "ok (core.num.U64.from_be_bytes", "Sponge.lean")

    def test_inverse_a_lane_that_does_not_end_the_block_breaks_the_proof_of_the_sponge(self):
        self.check_changed_rust("keccak.Shake256.advance { self with state := a } keccak.LANE_BYTES",
                                "keccak.Shake256.advance { self with state := a } 7#usize", "Sponge.lean")

    def test_inverse_a_wrong_padding_byte_breaks_the_proof_of_shake256(self):
        self.check_changed_rust("def keccak.PADDING_FIRST_BYTE : Std.U8 := 31#u8",
                                "def keccak.PADDING_FIRST_BYTE : Std.U8 := 30#u8", "Sponge.lean")

if __name__ == "__main__":
    unittest.main()
