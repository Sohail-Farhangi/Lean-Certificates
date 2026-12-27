module

public import Szemeredi.MomentsInfinite
public import Szemeredi.MomentsCompatibility

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction coordinate field Hierarchy Motion)
open Szemeredi.Seeds (RelativeTo localField le_localField)

variable {J X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν ω β : ProbabilityMeasure (Cell J X)}
  {D : FaceAction S J X} {q : Ultrafilter S}


/-! ## Passing a hierarchy and witness freshness to a finite downset -/

open Szemeredi.Graph (field_le coord_le comap_field relative_map)

theorem field_mono {S T : Set J} (h : S ⊆ T) : field X S ≤ field X T :=
  iSup_le fun _ => iSup_le fun hi => le_localField _ (h hi)

theorem field_cut (X : Type) [MeasurableSpace X] (A : Finset J) (E : Set A) :
    (field X E).comap (cut A) = field X (Subtype.val '' E) := by
  rw [comap_field]
  apply le_antisymm
  · exact iSup_le fun i => iSup_le fun hi =>
      le_localField (coordinate X) (mem_image_of_mem Subtype.val hi)
  · refine iSup_le fun i => iSup_le fun hi => ?_
    obtain ⟨v, hv, rfl⟩ := hi
    exact le_localField (fun j : A => coordinate X j.val) hv

theorem coordinate_cut (X : Type) [MeasurableSpace X] (A : Finset J) (j : A) :
    (coordinate X j).comap (cut A) = coordinate X j.val := by
  rw [coordinate, MeasurableSpace.comap_comp]
  rfl

variable [PartialOrder J] {A : Finset J}

def FreeOn (ρ : ProbabilityMeasure (Cell J X)) (j : J) : Prop :=
  RelativeTo (ρ : Measure (Cell J X)) (coordinate X j)
    (field X {i | ¬ j ≤ i}) (field X (Iio j))

theorem field_parents (hl : IsLowerSet (A : Set J)) (j : A) :
    (field X (Iio j)).comap (cut A) = field X (Iio j.val) := by
  rw [field_cut]
  have he : Subtype.val '' Iio j = Iio j.val := by
    ext t
    exact ⟨fun ⟨i,hi,e⟩ => e ▸ (show i.val < j.val from hi),
      fun h => ⟨⟨t, hl (le_of_lt h) j.prop⟩, h, rfl⟩⟩
  rw [he]

theorem FreeOn.cut {j : A} (h : FreeOn ρ j.val) (hl : IsLowerSet (A : Set J)) :
    FreeOn (trimmed ρ A) j := by
  apply relative_map (cut_mp ρ A) (coord_le _) (field_le _) (field_le _)
  rw [coordinate_cut, field_cut, field_parents hl]
  refine Seeds.RelativeTo.shrink h (coord_le _) (field_le _) (field_mono ?_) (field_mono ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact hi
  · intro i hi
    exact ⟨⟨i, hl (le_of_lt hi) j.prop⟩, not_le_of_gt hi, rfl⟩

theorem hierarchy_cut [MeasurableEq X] (h : Hierarchy ρ ν) (hl : IsLowerSet (A : Set J)) :
    Hierarchy (trimmed ρ A) (trimmed ν A) := by
  refine ⟨fun j => FreeOn.cut (h.relative j.val) hl, ?_, ?_⟩
  · intro j i hij
    obtain ⟨f, hf, he, he'⟩ := h.restrict j.val i.val hij
    have ha : MeasurableSet {z : Cell A X | z i = f (z j)} :=
      measurableSet_eq_fun (measurable_pi_apply _) (hf.comp (measurable_pi_apply _))
    refine ⟨f, hf, ?_, ?_⟩
    · rw [← (cut_mp ρ A).map_eq]
      exact (ae_map_iff (cut_meas A).aemeasurable ha).mpr he
    · rw [← (cut_mp ν A).map_eq]
      exact (ae_map_iff (cut_meas A).aemeasurable ha).mpr he'
  · intro j
    rw [← (cut_mp ρ A).map_eq, ← (cut_mp ν A).map_eq,
      Measure.map_map (measurable_pi_apply _) (cut_meas _),
      Measure.map_map (measurable_pi_apply _) (cut_meas _)]
    exact h.agree j.val

theorem free_maximal {j : J} (h : FreeOn ν j) (hj : IsMax j) : IndependentAt ν j := by
  have he : {i | i ≠ j} = {i | ¬ j ≤ i} := by
    ext i
    exact ⟨fun h' h => h' (le_antisymm (hj h) h),
      fun h' e => h' (show j ≤ i from e.symm ▸ le_rfl)⟩
  unfold IndependentAt
  rw [he]
  exact h

end Szemeredi.Moments.Grid
