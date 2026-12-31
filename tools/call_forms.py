# Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
"""The ways the C library places a result and its operands when it calls the field, the additions of points and the
arithmetic modulo n.

A theorem about `p521_field_mul` is worth nothing for `p521_field_mul(&x, &x, &y)` if it asks for a result
that is not an operand. This reads every call of the library, and says which placement of
c/proofs/Operands.v it is, so that a call that no theorem covers is refused. The functions whose theorems
take no placement ask for a result apart from their operands: a call that writes over one is refused.
"""

import re

# The functions whose theorems take a placement of three elements, points or scalars, and the places of these three among the
# arguments: the result, then the two operands.
PLACED_FUNCTIONS = {
    "p521_field_add": (0, 1, 2),
    "p521_field_sub": (0, 1, 2),
    "p521_field_mul": (0, 1, 2),
    "p521_field_select": (0, 2, 3),
    "p521_jacobian_add_unchecked": (0, 1, 2),
    "p521_jacobian_add_checked": (0, 1, 2),
    "p521_scalar_add": (0, 1, 2),
    "p521_scalar_mul": (0, 1, 2),
}

# The functions whose theorems take a placement of a result and its operand.
UNARY_FUNCTIONS = ("p521_field_negate", "p521_field_double", "p521_field_mul_small", "p521_field_square",
                   "p521_field_square_inlined",
                   "p521_field_negate_if", "p521_field_copy", "p521_affine_copy", "p521_jacobian_copy",
                   "p521_affine_negate", "p521_jacobian_negate", "p521_jacobian_double",
                   "p521_jacobian_add_affine_unchecked", "p521_jacobian_add_affine_checked",
                   "p521_scalar_copy", "p521_scalar_negate")

# The functions whose theorems ask for a result apart from the operands: the result comes first.
APART_FUNCTIONS = ("p521_field_square_repeatedly", "p521_field_invert", "p521_field_sqrt",
                   "p521_field_equals", "p521_scalar_select")

# (the result is the left operand, the result is the right one, the operands are the same) -> placement
PLACEMENTS = {
    (False, False, False): "all_apart",
    (False, False, True): "left_is_right",
    (True, False, False): "result_is_left",
    (False, True, False): "result_is_right",
    (True, True, True): "all_the_same",
}


class CallError(Exception):
    """A call that is not understood, or that no theorem covers."""


def without_comments(source):
    """The text of a C file, its comments blanked, its lines kept."""
    return re.sub(r"/\*.*?\*/", lambda comment: re.sub(r"[^\n]", " ", comment.group()), source, flags=re.DOTALL)


def arguments_of(code, start):
    """The arguments of a call whose opening parenthesis is just before `start`."""
    arguments, depth, argument = [], 0, ""
    for character in code[start:]:
        if character == ")" and depth == 0:
            return [*arguments, " ".join(argument.split())]
        if character == "," and depth == 0:
            arguments.append(" ".join(argument.split()))
            argument = ""
            continue
        depth += {"(": 1, "[": 1, ")": -1, "]": -1}.get(character, 0)
        argument += character
    raise CallError("a call without an end")


def placement_of(function, arguments):
    if function in UNARY_FUNCTIONS:
        return "in_place" if arguments[0] == arguments[1] else "operand_apart"
    if function in APART_FUNCTIONS:
        return "apart" if arguments[0] not in arguments[1:] else "result_is_an_operand"
    result_place, left_place, right_place = PLACED_FUNCTIONS[function]
    if len(arguments) <= right_place:
        raise CallError(f"{function}: too few arguments: {arguments}")
    result, left, right = arguments[result_place], arguments[left_place], arguments[right_place]
    return PLACEMENTS[(result == left, result == right, left == right)]


def calls_of(source, function):
    """(line, placement) of each call of a function in the text of a C file, its definition left out."""
    code = without_comments(source)
    for name in re.finditer(rf"\b{function}\b", code):
        line = code.count("\n", 0, name.start()) + 1
        # A statement that names a function and throws the name away: it tells the compiler that the function is known.
        if code[:name.start()].endswith("(void)") and code[name.end():].startswith(";"):
            continue
        if not code[name.end():].startswith("("):
            raise CallError(f"line {line}: {function} is used without being called")
        arguments = arguments_of(code, name.end() + 1)
        is_definition = any(re.match(r"(const )?p521_(field_element|affine_point|jacobian_point|scalar) \*", argument)
                            for argument in arguments)
        if not is_definition:
            yield line, placement_of(function, arguments)


CHECKED_FUNCTIONS = (*PLACED_FUNCTIONS, *UNARY_FUNCTIONS, *APART_FUNCTIONS)


def placements_of_the_library(library_folder):
    """Every placement that the library uses, with the places of its calls, function by function."""
    placements = {function: {} for function in CHECKED_FUNCTIONS}
    for file in sorted((library_folder / "src").rglob("*.[ch]")):
        source = file.read_text()
        for function in CHECKED_FUNCTIONS:
            for line, placement in calls_of(source, function):
                place = f"{file.relative_to(library_folder)}:{line}"
                placements[function].setdefault(placement, []).append(place)
    return placements


def proved_placements(operands_text, type_name="placement"):
    """The placements that c/proofs/Operands.v defines, and that the theorems of the field hold for."""
    definition = re.search(rf"Inductive {type_name} : Type :=(.*?)\.\n", operands_text, re.DOTALL)
    if definition is None:
        raise CallError(f"Operands.v: no definition of {type_name}")
    return set(re.findall(r"\|\s*(\w+)", definition.group(1)))


def promised_placement(function):
    """What the promise of a function says of its result: the placement it takes, or nothing."""
    if function in UNARY_FUNCTIONS:
        return "WITH layout : unary_placement,"
    if function in PLACED_FUNCTIONS:
        return "WITH layout : placement,"
    return None


def check_call_forms(library_folder, operands_text, specs_text):
    """Refuses a call whose placement no theorem covers. Gives the count of the calls of each function."""
    known_placements = {"placement": proved_placements(operands_text),
                        "unary_placement": proved_placements(operands_text, "unary_placement"),
                        "apart": {"apart"}}
    call_counts = {}
    for function, placements in placements_of_the_library(library_folder).items():
        promise = re.search(rf"DECLARE _{function}\n(.*?)\n  POST", specs_text, re.DOTALL)
        if promise is None:
            raise CallError(f"{function}: no promise")
        wanted = promised_placement(function)
        if wanted is not None and wanted not in promise.group(1):
            raise CallError(f"{function}: its promise does not take a placement")
        if wanted is not None and "layout : placement" in promise.group(1) and function in UNARY_FUNCTIONS:
            raise CallError(f"{function}: its promise takes three elements")
        kind = "apart" if wanted is None else wanted.split(" : ")[1].rstrip(",")
        for placement, places in placements.items():
            if placement not in known_placements[kind]:
                raise CallError(f"{places[0]}: {function} is called with {placement}, which no theorem covers")
        call_counts[function] = {placement: len(places) for placement, places in placements.items()}
    return call_counts
