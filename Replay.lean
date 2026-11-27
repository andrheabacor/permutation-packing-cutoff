import Lean.Replay
import Lean.Util.Path

open Lean

/-- Recheck the serialized project declarations against a fresh standard library environment. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Std, importAll := true}] {} 0
  let built ← importModules #[{module := `PackingCutoff}] {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    let owner := (built.getModuleIdxFor? name).map fun i => built.header.moduleNames[i.toNat]!
    if owner.any (`PackingCutoff).isPrefixOf && !info.isUnsafe && !info.isPartial then
      if info matches .axiomInfo _ then
        throw <| IO.userError s!"Unexpected project axiom {name}"
      decls := decls.insert name info
  let targets := [`PackingCutoff.arbitrary_delay, `PackingCutoff.length_dependent_lower_bound,
                  `PackingCutoff.no_universal_cutoff]
  for name in targets do
    unless decls.contains name do throw <| IO.userError s!"Missing proof {name}"
  let checked ← Environment.replay decls base
  for (name, _) in decls.toList do
    unless (checked.find? name).isSome do throw <| IO.userError s!"Declaration was not replayed: {name}"
  IO.println s!"Lean kernel replay passed for {decls.size} safe project declarations."
  for name in targets do IO.println s!"Verified {name}"
