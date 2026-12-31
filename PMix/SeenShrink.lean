module

public import PMix.SeenResize

/-! # Placement of the smaller section in the earlier base -/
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



variable {v : U.states ω}

include A in
theorem base_shrink (h : U.Link u.val v.val) (hp : p ∈ domain v.val.1.1 v.val.1.2) :
    (planeStretch u.val.2.1 p).1 ∈ base u.val.1.1 ∧ 0 ≤ (planeStretch u.val.2.1 p).2 := by
  obtain ⟨l,hl,he,_⟩ := (A.returns h).path
  have hc := (A.ratio u).1
  have hw : ∀ i, 0 < (u.val.2.1 • v.val.1.1) i :=
    fun i ↦ mul_pos hc ((A.layout v).pos i)
  have hf : u.val.2.1 • v.val.1.1 ≤ u.val.1.1 := width_mono (hl.width_iff.mpr ⟨hw,he⟩)
  obtain ⟨i,hi,hy⟩ := hp
  have hx := (piece_smul hc).mpr hi
  have hr := reversal_valid (n+1)
  have hm := piece_subset_base hr.1 (fun j ↦ (hr.2.2 j).1) hw i hx
  exact ⟨⟨hm.1,hm.2.trans_le (Finset.sum_le_sum fun k _ ↦ hf k)⟩,
    mul_nonneg (inv_pos.mpr hc).le hy.1⟩

end Admitted
end PMix.Reversal.Atlas
