module
public import Revision.RMinimal

/-! Typical values are adherent to the image of almost every orbit. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]

theorem visits (h : Z.Ergodic) {A : Set Z.Y} (ha : Z.Pos A) :
    ∀ᵐ z ∂Z.μ, ∃ j, Z.R j z ∈ A := by
  let B := (⋃ j, Z.R j ⁻¹' A)ᶜ
  have hb : MeasurableSet B := (MeasurableSet.iUnion fun j => (Z.mp j).measurable ha.1).compl
  have he : Z.μ B = 0 := by
    by_contra hn
    obtain ⟨j,hj⟩ := h B A ⟨hb,pos_iff_ne_zero.mpr hn⟩ ha
    obtain ⟨z,hz,hz'⟩ := nonempty_of_measure_ne_zero hj.2.ne'
    exact hz (Set.mem_iUnion.mpr ⟨j,hz'⟩)
  apply ae_iff.mpr
  apply measure_mono_null _ he
  intro z hz h'
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h'
  exact hz ⟨j,hj⟩

theorem typical (h : Z.Ergodic) {g : Z.Y → Y} (hg : Measurable g) :
    ∀ᵐ w ∂Z.μ, ∀ᵐ z ∂Z.μ, g w ∈ closure (Set.range fun j => g (Z.R j z)) := by
  let _ : Countable (↥(countableBasis Y)) := countable_countableBasis Y
  have hc (U : ↥(countableBasis Y)) :
      ∀ᵐ w ∂Z.μ, ∀ᵐ z ∂Z.μ, g w ∈ U.val → ∃ j, g (Z.R j z) ∈ U.val := by
    by_cases hp : 0 < Z.μ (g ⁻¹' U.val)
    · have hv := visits h (A:=g ⁻¹' U.val)
        ⟨hg (isOpen_of_mem_countableBasis U.property).measurableSet,hp⟩
      exact Eventually.of_forall fun _ => hv.mono fun _ hh _ => hh
    · have hv : ∀ᵐ w ∂Z.μ, w ∉ g ⁻¹' U.val :=
        ae_iff.mpr (by simpa only [not_not] using! nonpos_iff_eq_zero.mp (not_lt.mp hp))
      exact hv.mono fun _ hn => Eventually.of_forall fun _ hh => (hn hh).elim
  filter_upwards [ae_all_iff.mpr hc] with w hw
  filter_upwards [ae_all_iff.mpr hw] with z hz
  apply mem_closure_iff.mpr
  intro V ho hv
  obtain ⟨U,hu,hi,hs⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hv ho
  obtain ⟨j,hj⟩ := hz ⟨U,hu⟩ hi
  exact ⟨_,hs hj,j,rfl⟩

end Reduction

end Katznelson.Lifting
end
