import UnboundedDenominators
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Run with `lake env lean Audit.lean` after `lake build`. -/

example : OggCES.J0.TraceCongruence.IntegerCDT :=
  OggCES.CDT.WeakFields.integerCDT

example {K : Type*} [Field K] [NumberField K] (ι : K →ₐ[ℚ] ℂ) :
    OggCES.J0.CongruenceFourier.NumberFieldCDT ι :=
  OggCES.CDT.WeakFields.numberFieldCDT ι

#print axioms OggCES.CDT.WeakFields.integerCDT
#print axioms OggCES.CDT.WeakFields.numberFieldCDT

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let projectModules := env.allImportedModuleNames.map fun modName =>
    (`OggCES).isPrefixOf modName
  let mut thms : Nat := 0
  let mut decls : Nat := 0
  let mut found : Array Name := #[]
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    unless projectModules[idx.toNat]! do continue
    if ci.isTheorem then thms := thms + 1
    decls := decls + 1
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "unexpected axiom {ax} in {n}"
      unless found.contains ax do found := found.push ax
  if thms == 0 then throwError "no project theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems. Axioms: {found}"
