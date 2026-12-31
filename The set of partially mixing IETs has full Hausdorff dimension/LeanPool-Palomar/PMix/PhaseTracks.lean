module

public import PMix.PhaseUpdate

/-! # Forward phase samples follow the exact clock of a limiting path -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


open PMix.Twist PMix.Sectors
variable {z : ℕ → Book (n+2)}


include A in
theorem tracks_of_step (hz : Tuned (z 0))
    (h : ∀ j, z (j+1) = U.advance (P.pt j).val.2.2 (z j)) : P.Tracks z := by
  constructor
  · intro j
    induction j with
    | zero => exact hz
    | succ j ih => rw [h]; exact shear_tuned _ ih
  intro j
  induction j with
  | zero =>
    intro a b hab
    rw [scale,inv_one,one_mul] at hab
    have hi : Function.Injective (Period.coord (P.pt 0).val.1.2) :=
      (A.layout (P.pt 0)).board.indep
    rw [hi hab]
  | succ j ih =>
    rw [h,scale]
    apply shear_steers _ ih
    rw [cast_step,(P.edge j).2,inv_smul_smul₀ (A.ratio _).1.ne']

theorem tracks_quotient {w : ℕ → Book (n+2)} (hz : P.Tracks z) (hw : P.Tracks w) :
    P.Tracks (fun j ↦ quotient (z j) (w j)) :=
  ⟨fun j ↦ (hz.1 j).quotient (hw.1 j),fun j ↦ (hz.2 j).quotient (hw.2 j)⟩

end Path
end PMix.Reversal.Atlas
