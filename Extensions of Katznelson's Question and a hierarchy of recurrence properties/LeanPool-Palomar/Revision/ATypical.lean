module
public import Revision.AAction

/-! The image of a typical joint orbit contains almost all values in its closure. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {Z : Plane} {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]

theorem visits (h : Z.ergodic) {A : Set Z.X} (ha : MeasurableSet A ∧ 0 < Z.μ A) :
    ∀ᵐ z ∂Z.μ, ∃ j, Z.S j z ∈ A := by
  let B := (⋃ j, Z.S j ⁻¹' A)ᶜ
  have hb : MeasurableSet B := (MeasurableSet.iUnion fun j => (Z.mp j).measurable ha.1).compl
  have he : Z.μ B = 0 := by
    by_contra hn
    obtain ⟨j,hj⟩ := h B A hb ha.1 (pos_iff_ne_zero.mpr hn) ha.2
    obtain ⟨z,hz,hz'⟩ := nonempty_of_measure_ne_zero hj.ne'
    exact hz (Set.mem_iUnion.mpr ⟨j,hz'⟩)
  apply ae_iff.mpr
  apply measure_mono_null _ he
  intro z hz h'
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h'
  exact hz ⟨j,hj⟩

theorem typical (h : Z.ergodic) {g : Z.X → Y} (hg : Measurable g) :
    ∀ᵐ z ∂Z.μ, ∀ᵐ w ∂Z.μ, g w ∈ closure (Set.range fun j => g (Z.S j z)) := by
  let _ : Countable (↥(countableBasis Y)) := countable_countableBasis Y
  have hc (U : ↥(countableBasis Y)) :
      ∀ᵐ z ∂Z.μ, ∀ᵐ w ∂Z.μ, g w ∈ U.val → ∃ j, g (Z.S j z) ∈ U.val := by
    by_cases hp : 0 < Z.μ (g ⁻¹' U.val)
    · have hv := visits h (A:=g ⁻¹' U.val)
        ⟨hg (isOpen_of_mem_countableBasis U.property).measurableSet,hp⟩
      exact hv.mono fun _ hh => Eventually.of_forall fun _ _ => hh
    · have hv : ∀ᵐ w ∂Z.μ, w ∉ g ⁻¹' U.val :=
        ae_iff.mpr (by simpa only [not_not] using! nonpos_iff_eq_zero.mp (not_lt.mp hp))
      exact Eventually.of_forall fun _ => hv.mono fun _ hn hh => (hn hh).elim
  filter_upwards [ae_all_iff.mpr hc] with z hz
  filter_upwards [ae_all_iff.mpr hz] with w hw
  apply mem_closure_iff.mpr
  intro V ho hv
  obtain ⟨U,hu,hi,hs⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hv ho
  obtain ⟨j,hj⟩ := hw ⟨U,hu⟩ hi
  exact ⟨_,hs hj,j,rfl⟩

end Katznelson.Lifting.Averaging
end
