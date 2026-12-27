module
public import Revision.EHGenerate

/-! Finite-window approximation to each event in a prescribed future. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting MeasurableSpace
variable {Z : Process} {A B C : Set Z.Y}


open scoped symmDiff

theorem ring_approx (ha : MeasurableSet A) {r : ℤ} (hb : MeasurableSet[future Z A r] B)
    {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ ringC Z A r, Z.μ.real (U ∆ B) < ε := by
  have hu : Set.univ ∈ ringC Z A r := ⟨0,fun x y _ => by simp [bit]⟩
  have h := ring_le Z A r ha
  have hv := generation Z A r _ hb
  let : MeasurableSpace Z.Y := generateFrom (ringC Z A r)
  obtain ⟨U,hh,ht⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ:=Z.μ.trim h) (ringC_ring Z A r)
    ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr hu,by simp⟩
    rfl hv (ENNReal.ofReal_pos.mpr he)
  rw [trim_measurableSet_eq h ((measurableSet_generateFrom hh).symmDiff hv)] at ht
  exact ⟨U,hh,(ENNReal.toReal_lt_of_lt_ofReal ht)⟩

end Katznelson.TailBound
end
