module
public import Revision.XI2Family

/-! A directed family generating modulo null sets gives exactly the event approximation used at limits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal

namespace Levels
variable {Y : Process} {I : Type} {X : I → Process} (p : ∀ i, Factor Y (X i))

open scoped symmDiff
open MeasurableSpace

def Spans :=
  ∀ A, MeasurableSet A → ∃ B, MeasurableSet[MeasurableSpace.generateFrom (Early p)] B ∧ A =ᵐ[Y.μ] B

theorem join_approx [Nonempty I] (h : Directed (· ⊆ ·) (Events p)) (hs : Spans p) :
    Approx Y (fun Z => ∃ i, X i = Z) := by
  have hu : Set.univ ∈ Early p :=
    ⟨Classical.arbitrary I,MeasurableSet.univ,Set.univ,MeasurableSet.univ,EventuallyEq.rfl⟩
  have hl : MeasurableSpace.generateFrom (Early p) ≤ Y.meas := by
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨i,hi,_⟩
    exact hi
  intro A ha ε he
  obtain ⟨B,hb,e⟩ := hs A ha
  have hh : ∃ U ∈ Early p, Y.μ (U ∆ B) < ε := by
    let : MeasurableSpace Y.Y := MeasurableSpace.generateFrom (Early p)
    obtain ⟨U,hm,ht⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ:=Y.μ.trim hl) (early_ring p h)
      ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr hu,by simp⟩
      rfl hb he
    rw [trim_measurableSet_eq hl ((measurableSet_generateFrom hm).symmDiff hb)] at ht
    exact ⟨U,hm,ht⟩
  obtain ⟨U,⟨i,_,V,hv,f⟩,ht⟩ := hh
  refine ⟨_,⟨i,rfl⟩,p i,V,hv,?_,?_⟩
  · have h' : (p i).π ⁻¹' V \ A =ᵐ[Y.μ] U \ B := by
      filter_upwards [e,f] with y hy hz
      exact propext (and_congr (iff_of_eq hz.symm) (not_congr (iff_of_eq hy)))
    rw [measure_congr h']
    exact lt_of_le_of_lt (measure_mono (fun _ hx => Or.inl hx)) ht
  have h' : A \ (p i).π ⁻¹' V =ᵐ[Y.μ] B \ U := by
    filter_upwards [e,f] with y hy hz
    exact propext (and_congr (iff_of_eq hy) (not_congr (iff_of_eq hz.symm)))
  rw [measure_congr h']
  exact lt_of_le_of_lt (measure_mono (fun _ hx => Or.inr hx)) ht
end Levels

end Katznelson.Lifting
end
