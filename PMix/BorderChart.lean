module

public import PMix.BorderClear
public import PMix.AccessUniform
public import PMix.CollisionDisplace

/-! # The exceptional set and its uniform area estimate -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open Border

def margin (u : U.states ω) (δ L : ℝ) : Set Plane :=
  ⋃ i, rim (position (reversal (n+1)).top u.val.1.1 i)
    (u.val.1.1 i) (u.val.1.2 i) δ⁻¹ (δ/6) L

theorem compact_margin (u : U.states ω) (δ L : ℝ) : IsCompact (margin u δ L) :=
  isCompact_iUnion fun _ ↦ compact_rim _ _ _ _ _ _

def boundary (u : U.states ω) (L : ℝ) := (A.Frame u).read ⁻¹' margin u δ L

theorem mboundary (u : U.states ω) (L : ℝ) : MeasurableSet (A.boundary u L) :=
  (compact_margin u δ L).measurableSet.preimage (A.Frame u).read_meas

def expense (n : ℕ) (δ : ℝ) := ((n:ℝ)+2)*(4+8*δ⁻¹)

theorem boundary_bound (u : U.states ω) {L : ℝ} (hl : 0 < L) :
    (A.Frame u).area.real (A.boundary u L) ≤ expense n δ * L := by
  rw [measureReal_def,(A.Frame u).area_apply]
  refine (measureReal_mono (image_preimage_subset _ _)
    (compact_margin u δ L).measure_lt_top.ne).trans ?_
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ ↦
    rim_bound hl (inv_pos.mpr A.reg.rich.pos) _ _ _ _).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,expense,mul_assoc]
  exact le_of_eq (by ring)

end Admitted
end PMix.Reversal.Atlas
