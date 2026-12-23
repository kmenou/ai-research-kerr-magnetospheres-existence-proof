import Lean

/-! Print all declarations in the modules of this project for lean4export. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `KerrExtraction}] {} 0
  let mut names : Std.HashSet String := {}
  for m in env.header.modules, md in env.header.moduleData do
    if m.module.getRoot != `KerrExtraction then continue
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Not exportable: {ci.name}"
      let name := ci.name.toString
      if Syntax.decodeNameLit ("`" ++ name) != some ci.name then
        throw <| IO.userError s!"Cannot round trip {name}"
      names := names.insert name
  if names.isEmpty then throw <| IO.userError "No project declarations"
  for n in names.toArray.qsort (· < ·) do IO.println n

