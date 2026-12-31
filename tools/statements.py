# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""Checks that the theorems still say what statements/ records.

A theorem can keep its name and say less: a condition added, a definition changed. So the statements are
printed by Lean and Rocq and compared with recorded texts, and the files that define their words are
compared with recorded digests.
"""

import re

STATEMENTS_FOLDER = "statements"
DEFINING_FILES = "defining-files.sha256"
# The statements are printed between these two lines: Lake, the imports and the command that --runner puts
# before Lean and Rocq print lines of their own.
FIRST_MARK = "STATEMENTS"
LAST_MARK = "END OF STATEMENTS"
# What Lean writes in the place of a definition that it could not print: a change in it would not be seen.
NOT_PRINTED = "failed to pretty print"

# The folder of each Lean library of this project.
LEAN_LIBRARY_FOLDERS = {"P521Schnorr": "specification", "P521SchnorrRust": "rust"}
ROCQ_LIBRARY = "P521SchnorrC"
# The modules of c/import, which read the export of Lean and have no library of their own.
IMPORT_MODULES = ("ImportSpecification", "Same")


class StatementError(Exception):
    """A theorem that may no longer say what is recorded."""


def module_file(module):
    """The file of a module, from the folder of the proofs."""
    lean_folder = LEAN_LIBRARY_FOLDERS.get(module.split(".")[0])
    if lean_folder is not None:
        return f"{lean_folder}/{module.replace('.', '/')}.lean"
    folder = "import" if module.startswith(IMPORT_MODULES) else "proofs"
    return f"c/{folder}/{module}.v"


def imported_modules(file):
    """The modules of this project that a file imports."""
    text = file.read_text()
    if file.suffix == ".lean":
        libraries = "|".join(LEAN_LIBRARY_FOLDERS)
        return re.findall(rf"^(?:public )?import ((?:{libraries})\.[\w.]+)", text, re.MULTILINE)
    lists = re.findall(rf"^From {ROCQ_LIBRARY} Require (?:Import |Export )?([^.]*)\.", text, re.MULTILINE)
    lists += re.findall(rf"^Require Import ((?:{'|'.join(IMPORT_MODULES)})[^.]*)\.", text, re.MULTILINE)
    return [module for modules in lists for module in modules.split()]


def check_defining_files(proofs_folder, theorems):
    """Refuses a defining module, a file it imports or a unit of the C that has no recorded digest."""
    lines = (proofs_folder / STATEMENTS_FOLDER / DEFINING_FILES).read_text().splitlines()
    recorded_files = [line.split()[1] for line in lines]
    needed_files = [module_file(module) for language in theorems.values() for module in language["defined_in"]]
    needed_files += [f"c/units/{unit}.c" for unit in theorems["c"]["units"]]
    for file in recorded_files:
        if file.endswith((".lean", ".v")):
            needed_files += [module_file(module) for module in imported_modules(proofs_folder / file)]
    missing_files = sorted(set(needed_files) - set(recorded_files))
    if missing_files:
        raise StatementError(f"{DEFINING_FILES}: no digest of {', '.join(missing_files)}")


def lean_questions(proofs_folder, statements):
    """The Lean text that prints each statement and the definitions it speaks of."""
    imports = ["import Lean", *(f"import {module}" for module in statements["modules"])]
    defining_modules = ", ".join(statements["defined_in"])
    questions = [f"#statement_of {statement['theorem']} defined_in {defining_modules}"
                 for statement in statements["theorems"]]
    printer = (proofs_folder / "tools" / "statements.lean").read_text()
    return "\n".join([*imports, printer, f'#eval IO.println "{FIRST_MARK}"', *questions,
                      f'#eval IO.println "{LAST_MARK}"', ""])


def rocq_questions(statements, library=f"From {ROCQ_LIBRARY} "):
    """The Rocq text that prints each statement, with its implicit arguments.

    It imports nothing, so that each name is printed with its module.
    """
    questions = [f"Check {statement['theorem']}." for statement in statements["theorems"]]
    return "\n".join([f"{library}Require {' '.join(statements['proofs'])}.",
                      "Set Printing Implicit.", f'Goal True. idtac "{FIRST_MARK}". Abort.', *questions,
                      f'Goal True. idtac "{LAST_MARK}". Abort.', ""])


def between_the_marks(output):
    """The statements, without what else was printed before and after them."""
    answer = re.search(rf"^{FIRST_MARK}\n(.*?)^{LAST_MARK}$", output, re.DOTALL | re.MULTILINE)
    if answer is None:
        raise StatementError("the statements were not printed, or not to the end")
    if NOT_PRINTED in answer.group(1):
        raise StatementError("a definition was not printed: give its module a digest, with \"defined_in\"")
    return answer.group(1)


def check_statements(proofs_folder, language, output, build_folder):
    """Compares the statements that were printed with the ones recorded."""
    printed_statements = between_the_marks(output)
    recorded_file = proofs_folder / STATEMENTS_FOLDER / f"{language}.txt"
    printed_file = build_folder / f"statements-{language}.txt"
    printed_file.write_text(printed_statements)
    if recorded_file.read_text() != printed_statements:
        raise StatementError(f"the theorems do not say what {recorded_file.name} records; "
                             f"what they say now is in {printed_file}")


def check_rocq_words(printed_statements, statements):
    """Refuses a statement that speaks of a definition kept in a file of proofs, whose text can change."""
    for module in statements["proofs"]:
        if module in statements["defined_in"]:
            continue
        proved_names = {statement["theorem"] for statement in statements["theorems"]}
        for name in re.findall(rf"(?<![\w.]){module}\.\w+", printed_statements):
            if name not in proved_names:
                raise StatementError(f"a statement speaks of {name}, and {module_file(module)} is not recorded")
