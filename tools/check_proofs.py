#!/usr/bin/env python3
# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Checks that the theorems of theorems.json are proved, about the sources whose digests are recorded.

It replays every proof from nothing and ends with the list of the theorems and their axioms. It refuses a
source that changed, a proof left open, an axiom that is not in the list, a call of the library that no
theorem covers, and any answer of Lean or Rocq that it does not understand. It refuses a theorem that no
longer says what statements/ records under the same name, and a file of the proofs that Git does not follow,
because nobody else would have it. The Lean proofs are checked a second time by `leanchecker --fresh`, which
checks every declaration they rest on, Mathlib and Aeneas included, so that no compiled file that was
downloaded is believed. With --aeneas, it also translates the Rust again and refuses a difference.

With --crate, it exports from Lean the formulas, the encodings, the hash, the multiplication and the verdict of
specification/P521Schnorr/Export*.lean, and refuses another text than c/import/specification.txt. With --library, Rocq
reads this text and proves that the promises of the C speak of the same functions.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
from pathlib import Path

import call_forms
import ndjson_to_text_export
import statements as statement_records

PROOFS_FOLDER = Path(__file__).resolve().parent.parent

LEAN_LEFT_OPEN = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern", "opaque")
ROCQ_LEFT_OPEN = (
    "Admitted", "admit", "give_up", "Axiom", "Axioms", "Parameter", "Parameters", "Conjecture",
    "Hypothesis", "Hypotheses", "Variable", "Variables", "Context", "bypass_check",
)

ONLY_ROCQ_SOURCES = shutil.ignore_patterns("*.vo*", "*.glob", ".*.aux")

ROCQ_LIBRARY = statement_records.ROCQ_LIBRARY
ROCQ_TRANSLATION_LIBRARY = "P521SchnorrGenerated"
ROCQ_LIBRARIES = ("-Q", "translation", ROCQ_TRANSLATION_LIBRARY, "-Q", "proofs", ROCQ_LIBRARY)

# What Rocq reads of Lean: these functions, and all they rest on.
EXPORTED_MODULE = "P521Schnorr.ExportVerification"
EXPORTED_FUNCTIONS = tuple(f"P521Schnorr.Export.{function}" for function in (
    "uncheckedSumWithAffine", "checkedSum", "oppositeY", "isAffinePoint", "isSamePoint", "isOnCurve", "generatorX",
    "generatorY", "pointEncoding", "pointAnswer", "noncePointBytes", "responseBytes", "joinedBytes",
    "generatorMinusPoint", "isPoint", "areTables", "shake", "hashOfDraft", "challengeOf", "accepts"))
EXPORTED_TEXT = "c/import/specification.txt"
# Rocq reads the translation of the whole library, one long list of definitions, by recursion: with the usual
# 8 MiB of stack it stops on a segmentation fault. The shell raises the limit to the deepest one allowed,
# which Python cannot do for itself on every system.
DEEPEST_STACK = ["sh", "-c", 'ulimit -s "$(ulimit -H -s)" && exec "$@"', "deepest-stack"]


class CheckError(Exception):
    """A reason to refuse the proofs."""


def read_theorems(proofs_folder):
    return json.loads((proofs_folder / "theorems.json").read_text())


# ---- The sources ----


def check_digests(digests_file, sources_folder, recorded_event="its translation"):
    """Compares each source with the digest that was recorded at the event named."""
    lines = digests_file.read_text().splitlines()
    if not lines:
        raise CheckError(f"{digests_file.name}: no digest")
    for line in lines:
        recorded_digest, source_name = line.split()
        source_bytes = (sources_folder / source_name).read_bytes()
        digest = hashlib.sha256(source_bytes).hexdigest()
        if digest != recorded_digest:
            raise CheckError(f"{source_name}: changed since {recorded_event}, SHA-256 {digest}")


def files_of_the_proofs(proofs_folder):
    """Every file that a replay reads here: the proofs, what they are about, and what is recorded."""
    files = [proofs_folder / name for name in ("theorems.json", "lakefile.toml", "lake-manifest.json",
                                               "lean-toolchain")]
    for folder, pattern in (("specification", "*.lean"), ("rust", "*.lean"), ("c", "*.v"), ("c/import", "*.txt"), ("c/units", "*.c"),
                            ("tools", "*.*"), (statement_records.STATEMENTS_FOLDER, "*")):
        files += (proofs_folder / folder).rglob(pattern)
    files += proofs_folder.glob("*/translated-sources.sha256")
    not_ours = ("__pycache__", "generated-clightgen")
    return sorted(file for file in files if not set(not_ours) & set(file.parts))


def check_git_follows(proofs_folder, files):
    """Refuses a file that a clone of the repository would not have."""
    listed = subprocess.run(["git", "ls-files", "-z"], cwd=proofs_folder, capture_output=True, text=True, check=False)
    if listed.returncode != 0:
        raise CheckError(f"{proofs_folder} is not a clone: Git cannot say which files it follows")
    followed_names = set(listed.stdout.split("\0"))
    names = [str(file.relative_to(proofs_folder)) for file in files]
    unknown_names = [name for name in names if name not in followed_names]
    if unknown_names:
        raise CheckError(f"not followed by Git: {', '.join(unknown_names)}")


def commit_of(folder):
    """The commit that the folder is at, and whether a file that Git follows has changed since."""
    commit = run(["git", "rev-parse", "HEAD"], folder).strip()
    changes = run(["git", "status", "--porcelain", "--untracked-files=no"], folder).strip()
    return f"commit {commit}" + (", with changes that are not committed" if changes else "")


# ---- The text of the proofs ----


def without_comments(text, opening, closing, line_comment):
    """The text with its nested comments, line comments and strings blanked."""
    kept = []
    depth = 0
    position = 0
    while position < len(text):
        if text.startswith(opening, position):
            depth += 1
            position += len(opening)
        elif depth > 0 and text.startswith(closing, position):
            depth -= 1
            position += len(closing)
        elif depth > 0:
            position += 1
        elif line_comment and text.startswith(line_comment, position):
            line_end = text.find("\n", position)
            position = len(text) if line_end == -1 else line_end
        elif text[position] == '"':
            string_end = text.find('"', position + 1)
            position = len(text) if string_end == -1 else string_end + 1
        else:
            kept.append(text[position])
            position += 1
    return "".join(kept)


def words_left_open(text, language):
    """The words that would leave a proof open, outside comments and strings."""
    if language == "lean":
        code, forbidden_words = without_comments(text, "/-", "-/", "--"), LEAN_LEFT_OPEN
    else:
        code, forbidden_words = without_comments(text, "(*", "*)", None), ROCQ_LEFT_OPEN
    return [word for word in forbidden_words if re.search(rf"(?<![\w.]){word}(?![\w'])", code)]


def check_texts(files, language):
    if not files:
        raise CheckError(f"no {language} file to read")
    for file in files:
        found_words = words_left_open(file.read_text(), language)
        if found_words:
            raise CheckError(f"{file.name}: {', '.join(found_words)}")


# ---- The axioms ----


def lean_axioms(output, theorem):
    """The axioms that `#print axioms` gives for a theorem."""
    if f"'{theorem}' does not depend on any axioms" in output:
        return []
    answer = re.search(rf"'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]", output)
    if answer is None:
        raise CheckError(f"{theorem}: no answer about its axioms")
    return [axiom.strip() for axiom in answer.group(1).split(",")]


def rocq_axioms(output, theorem):
    """The axioms that `Print Assumptions` gives, between the marks written around it."""
    answer = re.search(rf"BEGIN {re.escape(theorem)}\n(.*?)END {re.escape(theorem)}\n", output, re.DOTALL)
    if answer is None:
        raise CheckError(f"{theorem}: no answer about its axioms")
    if answer.group(1).strip() == "Closed under the global context":
        return []
    axioms = []
    # The type of an axiom goes on over the lines after its name: they start with spaces.
    for line in re.findall(r"^\S.*$", answer.group(1).replace("Axioms:\n", ""), re.MULTILINE):
        # A definition that Rocq took with a rule of its own, or with a check switched off: what it relies on is named.
        relied_on = re.fullmatch(r"[\w.']+ relies on (?:an? )?(.+)\.", line)
        axiom = relied_on or re.match(r"([\w.']+)\s*(?::|$)", line)
        if axiom is None:
            raise CheckError(f"{theorem}: an answer that is not understood: {line}")
        axioms.append(axiom.group(1))
    if not axioms:
        raise CheckError(f"{theorem}: an answer that is not understood")
    return list(dict.fromkeys(axioms))


def check_axioms(theorem, axioms, allowed_axioms):
    unexpected_axioms = sorted(set(axioms) - set(allowed_axioms))
    if unexpected_axioms:
        raise CheckError(f"{theorem}: rests on {', '.join(unexpected_axioms)}")


# ---- The statements ----


def check_defining_files(proofs_folder):
    """The files that define the words of the statements are the ones that were recorded."""
    statement_records.check_defining_files(proofs_folder, read_theorems(proofs_folder))
    digests_file = proofs_folder / statement_records.STATEMENTS_FOLDER / statement_records.DEFINING_FILES
    check_digests(digests_file, proofs_folder, "the statements were recorded")


# ---- Lean and Rocq ----


def stopped_by(signal_number):
    signal_name = signal.Signals(signal_number).name
    if signal_number == signal.SIGKILL:
        return f"stopped by {signal_name}, as a system short of memory does: the proofs need 8 GB"
    return f"stopped by {signal_name}"


def run(command, folder, environment=None):
    result = subprocess.run(
        command, cwd=folder, env=environment, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        check=False,
    )
    command_text = " ".join(map(str, command))
    if result.returncode < 0:
        raise CheckError(f"{command_text}: {stopped_by(-result.returncode)}\n{result.stdout}")
    if result.returncode != 0:
        raise CheckError(f"{command_text}\n{result.stdout}")
    return result.stdout



def check_translation(proofs_folder, crate_folder, aeneas_folder, build_folder, runner):
    """Translates the crate again, and compares the result with the files that the proofs read."""
    output_folder = build_folder / "translation"
    if output_folder.exists():
        shutil.rmtree(output_folder)
    environment = dict(os.environ, CARGO_RUNNER=" ".join(runner) or "env")
    run([proofs_folder / "tools" / "translate_rust.sh", crate_folder, aeneas_folder, build_folder,
         output_folder], proofs_folder, environment)
    for name in ("Types.lean", "Funs.lean", "TableBytes.lean"):
        path = Path("P521SchnorrRust") / "Translation" / name
        if (output_folder / path).read_bytes() != (proofs_folder / "rust" / path).read_bytes():
            raise CheckError(f"{name}: not what the translation writes for these sources")


def check_exported_text(proofs_folder, runner):
    """Exports the functions of `Export*.lean` from Lean again, and compares the text with the one that Rocq reads. Lean
    has compiled them just before."""
    exported = run([*runner, "lake", "env", "leanexport", EXPORTED_MODULE, "--", *EXPORTED_FUNCTIONS], proofs_folder)
    # What the runner prints is not part of the export: each of its records is one line between braces.
    records = [line for line in exported.splitlines() if line.startswith("{")]
    if "\n".join([*ndjson_to_text_export.convert(records), ""]) != (proofs_folder / EXPORTED_TEXT).read_text():
        raise CheckError(f"{EXPORTED_TEXT}: not what Lean exports for {EXPORTED_MODULE}")


def check_rust(proofs_folder, crate_folder, build_folder, runner):
    """Replays the proofs of the Rust. Gives the theorems with their axioms."""
    statements = read_theorems(proofs_folder)["rust"]
    check_defining_files(proofs_folder)
    check_digests(proofs_folder / "rust" / "translated-sources.sha256", crate_folder)
    files = sorted((proofs_folder / "specification").rglob("*.lean"))
    files += sorted((proofs_folder / "rust").rglob("*.lean"))
    check_texts(files, "lean")

    # The outputs of this project only: the packages are somewhere else.
    earlier_outputs = proofs_folder / ".lake" / "build"
    if earlier_outputs.exists():
        shutil.rmtree(earlier_outputs)
    run([*runner, "lake", "build"], proofs_folder)
    check_exported_text(proofs_folder, runner)
    for module in statements["modules"]:
        run([*runner, "lake", "env", "leanchecker", "--fresh", module], proofs_folder)

    statements_file = build_folder / "Statements.lean"
    statements_file.write_text(statement_records.lean_questions(proofs_folder, statements))
    output = run([*runner, "lake", "env", "lean", statements_file], proofs_folder)
    statement_records.check_statements(proofs_folder, "rust", output, build_folder)

    questions_file = build_folder / "Axioms.lean"
    questions = [f"import {module}" for module in statements["modules"]]
    questions += [f"#print axioms {statement['theorem']}" for statement in statements["theorems"]]
    questions_file.write_text("\n".join([*questions, ""]))
    output = run([*runner, "lake", "env", "lean", questions_file], proofs_folder)
    return axioms_of_theorems(statements, output, lean_axioms)


def joining_theorems(statements):
    """The theorems that speak of the whole library, and not of one of its functions."""
    return [{"function": "the whole library", "source": "c/proofs", "theorem": theorem}
            for theorem in statements["joined_by"]]


def check_c(proofs_folder, library_folder, build_folder, runner):
    """Replays the proofs of the C. Gives the theorems with their axioms."""
    statements = read_theorems(proofs_folder)["c"]
    # The theorems that speak of the whole library are asked for like the others.
    statements["theorems"].extend(joining_theorems(statements))
    check_defining_files(proofs_folder)
    check_digests(proofs_folder / "c" / "translated-sources.sha256", library_folder)
    c_proofs = proofs_folder / "c" / "proofs"
    check_texts(sorted(c_proofs.glob("*.v")), "rocq")
    promises = "\n".join(file.read_text() for file in sorted(c_proofs.glob("*Specs.v")))
    call_forms.check_call_forms(library_folder, (c_proofs / "Operands.v").read_text(), promises)

    rocq_folder = build_folder / "rocq"
    if rocq_folder.exists():
        shutil.rmtree(rocq_folder)
    (rocq_folder / "translation").mkdir(parents=True)
    rocq = [*runner, *DEEPEST_STACK, "coqc", *ROCQ_LIBRARIES]
    for unit in statements["units"]:
        run(["clightgen", "-normalize", "-std=c11", "-DP521_SCHNORR_PORTABLE_INT128",
             f"-I{library_folder / 'src'}", f"-I{library_folder / 'include'}",
             "-o", rocq_folder / "translation" / f"{unit}.v",
             proofs_folder / "c" / "units" / f"{unit}.c"], proofs_folder)
        run([*rocq, f"translation/{unit}.v"], rocq_folder)
    shutil.copytree(proofs_folder / "c" / "proofs", rocq_folder / "proofs", ignore=ONLY_ROCQ_SOURCES)
    for proof in statements["proofs"]:
        run([*rocq, f"proofs/{proof}.v"], rocq_folder)

    (rocq_folder / "Statements.v").write_text(statement_records.rocq_questions(statements))
    output = run([*rocq, "Statements.v"], rocq_folder)
    statement_records.check_rocq_words(statement_records.between_the_marks(output), statements)
    statement_records.check_statements(proofs_folder, "c", output, build_folder)

    library = f"From {ROCQ_LIBRARY} "
    (rocq_folder / "Questions.v").write_text(rocq_axiom_questions(statements, library))
    output = run([*rocq, "Questions.v"], rocq_folder)
    return axioms_of_theorems(statements, output, rocq_axioms)


def rocq_axiom_questions(statements, library=""):
    """The Rocq text that asks what each theorem rests on, with marks around each answer."""
    questions = [f"{library}Require {' '.join(statements['proofs'])}."]
    for statement in statements["theorems"]:
        theorem = statement["theorem"]
        questions += [f'Goal True. idtac "BEGIN {theorem}". Abort.', f"Print Assumptions {theorem}.",
                      f'Goal True. idtac "END {theorem}". Abort.']
    return "\n".join([*questions, ""])


def check_equality(proofs_folder, build_folder, runner):
    """Rocq reads the formulas and the encodings that Lean exports, and proves that they are those the promises of the C
    speak of. The proofs of the C have been replayed just before: their folder holds these promises, compiled."""
    statements = read_theorems(proofs_folder)["equality"]
    source_folder = proofs_folder / "c" / "import"
    check_texts(sorted(source_folder.glob("*.v")), "rocq")
    import_folder = build_folder / "rocq" / "import"
    shutil.copytree(source_folder, import_folder, ignore=ONLY_ROCQ_SOURCES)
    libraries = [f"../{option}" if option in ("translation", "proofs") else option for option in ROCQ_LIBRARIES]
    rocq = [*runner, *DEEPEST_STACK, "coqc", *libraries]
    for module in statements["proofs"]:
        run([*rocq, f"{module}.v"], import_folder)

    (import_folder / "Statements.v").write_text(statement_records.rocq_questions(statements, library=""))
    output = run([*rocq, "Statements.v"], import_folder)
    statement_records.check_rocq_words(statement_records.between_the_marks(output), statements)
    statement_records.check_statements(proofs_folder, "equality", output, build_folder)

    (import_folder / "Questions.v").write_text(rocq_axiom_questions(statements))
    output = run([*rocq, "Questions.v"], import_folder)
    return axioms_of_theorems(statements, output, rocq_axioms)


def axioms_of_theorems(statements, output, read_axioms):
    """Each statement with its axioms, all of them allowed."""
    proved_statements = []
    for statement in statements["theorems"]:
        axioms = read_axioms(output, statement["theorem"])
        check_axioms(statement["theorem"], axioms, statements["allowed_axioms"])
        proved_statements.append((statement, axioms))
    return proved_statements


def print_proved(language, proved_statements):
    print(f"{language}: {len(proved_statements)} theorems proved")
    for statement, axioms in proved_statements:
        print(f"  {statement['function']} ({statement['source']}): {statement['theorem']}")
        print(f"    axioms: {', '.join(axioms) or 'none'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--crate", type=Path, help="folder of the Rust crate; checks its proofs")
    parser.add_argument("--library", type=Path, help="folder of the C library; checks its proofs")
    parser.add_argument("--aeneas", type=Path, help="folder of Aeneas; translates the crate again")
    parser.add_argument("--build", type=Path, default=PROOFS_FOLDER / "_build", help="folder for the outputs")
    parser.add_argument("--runner", default="", help="a command to put before Lean and Rocq")
    arguments = parser.parse_args()
    if arguments.crate is None and arguments.library is None:
        parser.error("nothing to check: give --crate, --library or both")
    if arguments.aeneas is not None and arguments.crate is None:
        parser.error("--aeneas translates the crate: give --crate")

    arguments.build.mkdir(parents=True, exist_ok=True)
    build_folder = arguments.build.resolve()
    runner = arguments.runner.split()
    proved_statements = {}
    try:
        check_git_follows(PROOFS_FOLDER, files_of_the_proofs(PROOFS_FOLDER))
        if arguments.crate is not None:
            crate_folder = arguments.crate.resolve()
            if arguments.aeneas is not None:
                check_translation(PROOFS_FOLDER, crate_folder, arguments.aeneas.resolve(), build_folder, runner)
            proved_statements["Rust"] = check_rust(PROOFS_FOLDER, crate_folder, build_folder, runner)
        if arguments.library is not None:
            proved_statements["C"] = check_c(PROOFS_FOLDER, arguments.library.resolve(), build_folder, runner)
            proved_statements["The C against Lean"] = check_equality(PROOFS_FOLDER, build_folder, runner)
    except (CheckError, call_forms.CallError, statement_records.StatementError, OSError) as error:
        print(f"refused: {error}", file=sys.stderr)
        return 1
    for language, statements in proved_statements.items():
        print_proved(language, statements)
    print(f"proofs: {commit_of(PROOFS_FOLDER)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
