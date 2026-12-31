module

public import Lean

/-!
# Extra cross-edition checks

The two environments below have definitions with the same names.
Do not merge them. At each of the selected names compare the types,
then follow definitions occurring in the statements in both directions.
Do not require the proof terms of theorems to agree. This check is in
addition to independent kernel replay and statement comparison.
-/
@[expose] public section
open Lean

def targets : List Name := [`PMix.theoremA,
      `PMix.Lebesgue.theoremA_completed,
      `PMix.Fixed.theoremB,
      `PMix.Fixed.equalityB,
      `PMix.Lebesgue.theoremB_completed,
      `PMix.Lebesgue.theoremB_pressure_completed,
      `PMix.Fixed.theoremC,
      `PMix.Lebesgue.theoremC_completed,
      `PMix.Fixed.Prism.explicitConstant,
      `PMix.Submission.theoremA,
      `PMix.Submission.theoremB,
      `PMix.Submission.theoremC]

def modular (m : Name) : Bool :=
  (`PCoeff).isPrefixOf m || (`PMix).isPrefixOf m || (`IET).isPrefixOf m ||
    (`Mixing).isPrefixOf m || m == `Palomar.Solution

def project (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let some m := env.allImportedModuleNames[i.toNat]? | return false
  return modular m || m == `PartialMixing

/-- Auxiliaries may be shared across sections in the combined file. An
identifier such as `foo._proof_1` need not denote the same subterm. Compare
their actual stored values at the occurrence's universe arguments instead.
No other term is replaced. A residual auxiliary is an error. -/
def generated (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_proof_" || s.startsWith "match_"
  | _ => false

def expandAux (env : Environment) (t : Expr) : IO Expr := do
  let mut r := t
  for _ in [:16] do
    let aux := r.getUsedConstants.filter fun n => generated n && project env n
    if aux.isEmpty then
      unless t == r || Kernel.isDefEqGuarded env {} t r do
        throw <| IO.userError "Expansion not definitionally equal to the original"
      return r
    for n in aux do
      match env.find? n with
      | some (.defnInfo _) | some (.thmInfo _) => pure ()
      | _ => throw <| IO.userError s!"Missing or unexpected helper {n}"
    r := r.replace fun e => match e with
      | .const n us =>
        if aux.contains n then
          (env.find? n).map fun info =>
            info.instantiateValueLevelParams! us (allowOpaque := true)
        else none
      | _ => none
  throw <| IO.userError "Unresolved generated helper"

def same (a b : Environment) (x y : Expr) : Bool :=
  x == y || (Kernel.isDefEqGuarded a {} x y && Kernel.isDefEqGuarded b {} x y)

def checkTypes (a b : Environment) : IO Unit := do
  let mut seen : NameSet := {}
  let mut work := targets
  let mut bodies : Nat := 0
  let mut converted : Nat := 0
  let mut expanded : Nat := 0
  let mut problems : Nat := 0
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    if seen.contains n || !(project a n || project b n) then continue
    seen := seen.insert n
    let some ca := a.find? n | throw <| IO.userError s!"Missing from modular: {n}"
    let some cb := b.find? n | throw <| IO.userError s!"Missing from standalone: {n}"
    let ta ← expandAux a ca.type
    let tb ← expandAux b cb.type
    if ta != ca.type || tb != cb.type then expanded := expanded + 1
    if ca.levelParams != cb.levelParams || !same a b ta tb then
      IO.println s!"Different type: {n}"
      problems := problems + 1
    else if ta != tb then
      converted := converted + 1
    for d in ta.getUsedConstants do work := d :: work
    for d in tb.getUsedConstants do work := d :: work
    match ca, cb with
    | .defnInfo x, .defnInfo y =>
      bodies := bodies + 1
      let vx ← expandAux a x.value
      let vy ← expandAux b y.value
      if vx != x.value || vy != y.value then expanded := expanded + 1
      if !same a b vx vy then
        IO.println s!"Different definition: {n}"
        problems := problems + 1
      else if vx != vy then
        converted := converted + 1
      for d in vx.getUsedConstants do work := d :: work
      for d in vy.getUsedConstants do work := d :: work
    | .inductInfo x, .inductInfo y =>
      unless x.ctors == y.ctors do throw <| IO.userError s!"Different constructors: {n}"
      work := x.ctors ++ work
    | .thmInfo _, .thmInfo _ | .ctorInfo _, .ctorInfo _
    | .recInfo _, .recInfo _ => pure ()
    | _, _ => throw <| IO.userError s!"Unexpected declaration kind: {n}"
  for n in targets do
    unless seen.contains n do throw <| IO.userError s!"Not checked: {n}"
  IO.println s!"Targets: {targets.length}; local types: {seen.toList.length}; definition bodies: {bodies}; pairs with expansions: {expanded}; nonstructural conversions: {converted}; mismatches: {problems}."
  if problems != 0 then throw <| IO.userError "Source editions disagree"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let a ← importModules #[{module := `PMix, importAll := true},
    {module := `PCoeff, importAll := true}, {module := `Palomar.Solution, importAll := true}] {}
  if a.allImportedModuleNames.any fun n => n == `PartialMixing || n == `Palomar.Challenge then
    throw <| IO.userError "Unexpected import in modular copy"
  let b ← importModules #[{module := `PartialMixing, importAll := true}] {}
  if b.allImportedModuleNames.any fun n => modular n || n == `Palomar.Challenge then
    throw <| IO.userError "Unexpected import in standalone copy"
  checkTypes a b
