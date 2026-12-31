/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Prints what a theorem says: its statement, then the definitions of this project that it speaks of. Those
of the specification and of the translated code are only named, with their module: their files are
recorded by their SHA-256. tools/statements.py puts the imports before this text and one `#statement_of`
per theorem after it, and compares the output with statements/rust.txt.
-/

open Lean Elab Command

-- Nothing is left out: a hidden argument or conversion can change what a statement says.
set_option pp.explicit true
set_option pp.coercions false

namespace P521Schnorr.Statements

/-- The modules of this project start with one of these names. -/
def ourLibraries : Array Name := #[`P521Schnorr, `P521SchnorrRust]

/-- The module that holds a definition. -/
def moduleOf (environment : Environment) (constant : Name) : Name :=
  match environment.getModuleIdxFor? constant with
  | some index => environment.header.moduleNames[index.toNat]!
  | none => .anonymous

/-- The definitions of this project that `expression` names, directly or through another one. A theorem
that a definition uses is left out: the kernel has checked it, and it adds nothing to what is said. -/
partial def namedDefinitions (environment : Environment) (found : Array Name) (expression : Expr) :
    Array Name :=
  expression.getUsedConstants.foldl (init := found) fun found constant =>
    let isOurs := ourLibraries.any (·.isPrefixOf (moduleOf environment constant))
    if !isOurs || found.contains constant then
      found
    else
      match environment.find? constant with
      | some (.thmInfo _) => found
      | some information =>
        let withType := namedDefinitions environment (found.push constant) information.type
        match information.value? with
        | some value => namedDefinitions environment withType value
        | none => withType
      | none => found

/-- `#statement_of theorem defined_in module, …`: the modules listed are recorded by their SHA-256. -/
elab "#statement_of " theoremName:ident " defined_in " recordedModules:ident,* : command => do
  let environment ← getEnv
  let asked := theoremName.getId
  let some information := environment.find? asked | throwError "{asked}: no such theorem"
  let recordedModules := recordedModules.getElems.map (·.getId)
  let mut lines := #[m!"theorem {asked} :{indentExpr information.type}"]
  for definition in namedDefinitions environment #[] information.type do
    let holder := moduleOf environment definition
    if recordedModules.contains holder then
      -- Only what the statement itself names: the rest is in the recorded files.
      if information.type.getUsedConstants.contains definition then
        lines := lines.push m!"  {definition}: {holder}"
    else
      let some value := (environment.find? definition).bind (·.value?)
        | throwError "{definition}: a statement that speaks of something that is not a definition"
      lines := lines.push m!"def {definition} :={indentExpr value}"
  logInfo (MessageData.joinSep lines.toList "\n")

end P521Schnorr.Statements
