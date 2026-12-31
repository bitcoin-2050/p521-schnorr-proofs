# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Tests of the proofs about the points, their bytes and the verification of a signature.

Those that change an instruction of the code and expect a proof to fail need Lean in the PATH; like the ones of
test_check_proofs.py, they are skipped when P521_LIBRARY is not set.
"""

import hashlib
import re
import shutil
import tempfile
import unittest
from pathlib import Path

import test_check_proofs as common  # it also adds the tools to the path
import check_proofs
import statements as statement_records
import translate_tables

PROOFS_FOLDER = common.PROOFS_FOLDER
TRANSLATION_FOLDER = Path("rust") / "P521SchnorrRust" / "Translation"
TRANSLATION = TRANSLATION_FOLDER / "Funs.lean"
TABLE = TRANSLATION_FOLDER / "TableBytes.lean"
TABLE_FILE_NAME = "tables/verification_generator_tables.bin"
FIELD_PRIME = 2**521 - 1


def translated_functions(module):
    """The functions and constants of a module of the crate that the translation holds, without the loops made from
    them, nor the copies and comparisons that Rust derives."""
    names = re.findall(rf"^(?:@\[.*\] )?def {module}\.([\w.]+)", (PROOFS_FOLDER / TRANSLATION).read_text(), re.MULTILINE)
    functions = {name.replace(".impl.", ".") for name in names if "_loop" not in name and ".Insts." not in name}
    return {name.replace(".", "::") for name in functions}


def proved_functions(source):
    theorems = check_proofs.read_theorems(PROOFS_FOLDER)["rust"]["theorems"]
    return {statement["function"] for statement in theorems if statement["source"] == source}


class CoverageTests(unittest.TestCase):
    # "Every function of src/point.rs" is said in the pages: a function that is added must have its theorem.
    def test_derived_every_function_of_the_points_has_its_theorem(self):
        # Not in the interface of the crate: the theorems of the additions cover them.
        private_functions = {"CommonDenominator::from_points", "AdditionTerms::finish"}
        functions = translated_functions("point")
        self.assertLessEqual(private_functions, functions)
        self.assertEqual(functions - private_functions, proved_functions("src/point.rs"))

    def test_derived_every_function_of_the_encodings_has_its_theorem(self):
        constants = {name for name in translated_functions("encoding") if name.isupper()}
        self.assertIn("POINT_RESERVED_BITS", constants)
        self.assertEqual(translated_functions("encoding") - constants, proved_functions("src/encoding.rs"))


    # "All that the crate runs to verify one signature" is said in the pages.
    def test_derived_every_function_of_the_verification_has_its_theorem(self):
        proved_on_the_way = {
            "wnaf": {"PublicNumber::word"},
            "tables": {"read_points"},
            "verify_multiply": {
                "odd_multiple_index", "odd_multiples", "RunningSum::point", "RunningSum::double", "RunningSum::add",
                "RunningSum::add_affine", "RunningSum::add_multiple", "MultiplicationPlan::new",
                "MultiplicationPlan::add_chunk_term", "MultiplicationPlan::run"},
            "verify": set(),
        }
        for module, private_functions in proved_on_the_way.items():
            functions = {name for name in translated_functions(module) if not name.split("::")[-1].isupper()}
            self.assertLessEqual(private_functions, functions, module)
            self.assertLessEqual(functions - private_functions, proved_functions(f"src/{module}.rs"), module)


class TableTests(unittest.TestCase):
    """The points that the proofs speak of are those of the file of the crate."""

    POINT = (0x0102).to_bytes(66, "big") + (0x0304).to_bytes(66, "big")

    def test_passing_a_point_is_written_with_its_two_numbers(self):
        self.assertEqual(list(translate_tables.points(self.POINT)), [(0x0102, 0x0304)])
        self.assertIn(f"  (0x{0x0102:0132x},\n    0x{0x0304:0132x})]", translate_tables.lean_text(self.POINT))

    def test_breaking_a_file_cut_in_the_middle_of_a_point_is_refused(self):
        with self.assertRaisesRegex(ValueError, "131 bytes: not a whole number of points"):
            translate_tables.lean_text(self.POINT[:-1])

    def test_neutral_leading_zeroes_are_kept(self):
        self.assertIn("0x" + "0" * 132, translate_tables.lean_text(bytes(132)))

    def test_inverse_the_file_of_the_crate_is_made_again_from_the_lean_text(self):
        numbers = re.findall(r"0x([0-9a-f]{132})", (PROOFS_FOLDER / TABLE).read_text())
        self.assertEqual(len(numbers), 2 * 520)
        digest = hashlib.sha256(bytes.fromhex("".join(numbers))).hexdigest()
        recorded = (PROOFS_FOLDER / "rust" / "translated-sources.sha256").read_text().splitlines()
        self.assertIn(f"{digest}  {TABLE_FILE_NAME}", recorded)

    def test_derived_the_lean_text_holds_nothing_else(self):
        text = (PROOFS_FOLDER / TABLE).read_text()
        numbers = re.findall(r"0x([0-9a-f]{132})", text)
        self.assertEqual(text, translate_tables.lean_text(bytes.fromhex("".join(numbers))))


class PrintedStatementTests(unittest.TestCase):
    MARKED = f"{statement_records.FIRST_MARK}\n{{}}\n{statement_records.LAST_MARK}\n"

    def test_passing_a_printed_definition_is_accepted(self):
        text = self.MARKED.format("def curve :=\n  3")
        self.assertEqual(statement_records.between_the_marks(text), "def curve :=\n  3\n")

    # Its text would stay the same whatever the definition becomes.
    def test_breaking_a_definition_that_lean_could_not_print_is_refused(self):
        text = self.MARKED.format("def curve :=\n  failed to pretty print expression (use 'set_option')")
        with self.assertRaisesRegex(statement_records.StatementError, "a definition was not printed"):
            statement_records.between_the_marks(text)

    def test_neutral_the_recorded_statements_are_all_printed(self):
        for language in ("rust", "c"):
            recorded = (PROOFS_FOLDER / statement_records.STATEMENTS_FOLDER / f"{language}.txt").read_text()
            self.assertNotIn(statement_records.NOT_PRINTED, recorded)


@common.NEEDS_THE_TOOLS
class EncodingSpecificationWithLeanTests(unittest.TestCase):
    """The bytes that the specification writes, against those that Python writes from the formulas of the draft."""

    # The largest coordinate, one with its high bit, a small one; both parities; both ends of the scalars.
    CASES = ((FIELD_PRIME - 1, 1, 0), (2**520 + 5, 2, 2**520 + 9), (7, 3, 2**256))

    def test_derived_the_signature_of_the_specification_is_the_one_of_the_formulas(self):
        questions = [f"#eval IO.println (toString (signatureEncoding {x} {y} {scalar}))" for x, y, scalar in self.CASES]
        check_proofs.run([*common.RUNNER, "lake", "build", "P521Schnorr.Encoding"], PROOFS_FOLDER)
        with tempfile.TemporaryDirectory() as folder:
            questions_file = Path(folder) / "Encodings.lean"
            questions_file.write_text("\n".join(["import P521Schnorr.Encoding", "open P521Schnorr", *questions, ""]))
            output = check_proofs.run([*common.RUNNER, "lake", "env", "lean", questions_file], PROOFS_FOLDER)
        answers = re.findall(r"^\[([0-9, ]*)\]$", output, re.MULTILINE)
        self.assertEqual(len(answers), len(self.CASES))
        for (x, y, scalar), answer in zip(self.CASES, answers):
            point_bytes = (x + 2**527 * (y % 2)).to_bytes(66, "big")
            scalar_bytes = scalar.to_bytes(66, "big")
            first_byte = point_bytes[0] | scalar_bytes[0] << 1
            expected = [first_byte, *point_bytes[1:], *scalar_bytes[1:]]
            self.assertEqual([int(byte) for byte in answer.split(", ")], expected, (x, y, scalar))


@common.NEEDS_THE_TOOLS
class ChangedPointCodeWithLeanTests(unittest.TestCase):
    """A proof that still passed once the code is wrong would prove nothing."""

    def setUp(self):
        temporary_folder = tempfile.TemporaryDirectory()
        self.addCleanup(temporary_folder.cleanup)
        self.proofs_folder = Path(temporary_folder.name).resolve() / "proofs"
        shutil.copytree(PROOFS_FOLDER, self.proofs_folder, ignore=common.NOT_COPIED)
        # The copy reads the packages of this repository: Lake downloads and compiles nothing.
        (self.proofs_folder / ".lake").mkdir()
        (self.proofs_folder / common.LEAN_PACKAGES).symlink_to((PROOFS_FOLDER / common.LEAN_PACKAGES).resolve())

    def check_changed_rust(self, old_text, new_text, broken_module, changed_file=TRANSLATION):
        """Changes the translation of the Rust, and expects the proofs of this module to be the ones that fail."""
        common.replace_once(self.proofs_folder / changed_file, old_text, new_text)
        with self.assertRaisesRegex(check_proofs.CheckError, f"error: .*{broken_module}.lean"):
            check_proofs.run([*common.RUNNER, "lake", "build", f"P521SchnorrRust.{broken_module}"], self.proofs_folder)

    def test_inverse_a_wrong_multiple_in_the_double_breaks_its_proof(self):
        self.check_changed_rust("let fe2 ← field.FieldElement.mul_small x_y_squared 8#u64",
                                "let fe2 ← field.FieldElement.mul_small x_y_squared 4#u64", "PointsAddition")

    # P + (-P) is infinity: the double would be wrong, and only for these points.
    def test_inverse_a_double_given_for_opposite_points_breaks_the_proof_of_the_sum(self):
        self.check_changed_rust("        then point.JacobianPoint.double self\n        else point.JacobianPoint.INFINITY",
                                "        then point.JacobianPoint.double self\n        else point.JacobianPoint.double self",
                                "PointsAddition")

    def test_inverse_a_reserved_bit_let_through_breaks_the_proof_of_the_reading(self):
        self.check_changed_rust("def encoding.POINT_RESERVED_BITS : Std.U8 := 126#u8",
                                "def encoding.POINT_RESERVED_BITS : Std.U8 := 124#u8", "EncodingsPoint")

    def test_inverse_two_causes_exchanged_break_the_proof_of_the_reading_of_a_signature(self):
        self.check_changed_rust("ok (core.result.Result.Err error.VerificationError.ResponseNotBelowOrder)",
                                "ok (core.result.Result.Err error.VerificationError.NonceNotOnCurve)", "EncodingsVerifier")

    # The last digit of the last point of the file.
    def test_inverse_one_wrong_digit_in_the_table_breaks_its_proof(self):
        last_digits = re.findall(r"0x[0-9a-f]{132}\)\]", (PROOFS_FOLDER / TABLE).read_text())
        self.assertEqual(len(last_digits), 1)
        last_number = last_digits[0].removesuffix(")]")
        changed_number = f"0x{int(last_number, 16) ^ 1:0132x}"
        self.check_changed_rust(last_number, changed_number, "TablesPoints", TABLE)

    # Without it, a sum that met a case that the short additions leave out would be answered as infinity.
    def test_inverse_a_multiplication_that_never_starts_again_breaks_its_proof(self):
        self.check_changed_rust("""  if b
  then
    verify_multiply.MultiplicationPlan.run plan
      verify_multiply.AdditionMode.Checked
  else ok result""", """  if b
  then ok result
  else ok result""", "Product")

    def test_inverse_a_verdict_that_does_not_look_at_the_equation_breaks_the_last_proof(self):
        self.check_changed_rust("    else ok (core.result.Result.Err error.VerificationError.EquationFails)",
                                "    else ok (core.result.Result.Ok ())", "Verify")


if __name__ == "__main__":
    unittest.main()
