module

public import PMix.MarkedActual

/-! # Every given geometric tape can be marked before the second extraction -/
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

namespace Marked
variable {z w : Film U ι} {b k : ℕ → ℕ}


theorem strip_real (hz : z ∈ actual U ω M) : strip z ∈ U.actual ω := by
  obtain ⟨b,k,hb,hk,ht⟩ := actual_realize hz
  exact Atlas.actual_of hb hk (strip_cont.continuousAt.tendsto.comp ht)

include A in
theorem lift_tape (M : ι → ProbabilityMeasure ℝ) {v : U.Tape} (hv : v ∈ U.actual ω) :
    ∃ z ∈ actual U ω M, strip z = v := by
  obtain ⟨b,k,hb,hk,ht⟩ := Atlas.actual_realize hv
  have hc := isCompact_univ_pi fun _ : ℤ ↦ box_compact (ι:=ι) A
  obtain ⟨z,_,a,ha,hl⟩ := hc.tendsto_subseq (x:=fun j ↦ film U ω M (b j) (k j))
    (fun _ _ _ ↦ screen_in A _ _)
  refine ⟨z,actual_of (b:=b ∘ a) (k:=k ∘ a) (hb.comp ha.tendsto_atTop)
    (hk.comp ha.tendsto_atTop) hl,?_⟩
  exact tendsto_nhds_unique (strip_cont.continuousAt.tendsto.comp hl)
    (ht.comp ha.tendsto_atTop)
theorem realize_adjacent (hz : z ∈ actual U ω M) :
    ∃ b k : ℕ → ℕ, Tendsto b atTop atTop ∧ Tendsto k atTop atTop ∧
      Tendsto (fun j ↦ screen U ω M (b j) (k j)) atTop (𝓝 (z 0)) ∧
      Tendsto (fun j ↦ screen U ω M (b j+1) (k j)) atTop (𝓝 (z 1)) := by
  obtain ⟨b,k,hb,hk,ht⟩ := actual_realize hz
  refine ⟨b,k,hb,hk,?_,?_⟩
  · simpa only [film,add_zero,Int.toNat_natCast] using tendsto_pi_nhds.mp ht 0
  have he (j : ℕ) : ((j:ℤ)+1).toNat = j+1 := by omega
  simpa only [film,he] using tendsto_pi_nhds.mp ht 1


end Marked
end PMix.Reversal.Atlas
