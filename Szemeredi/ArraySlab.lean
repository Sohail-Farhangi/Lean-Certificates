module
public import Szemeredi.ArrayBranch

/-! # Grouping independent auxiliaries by their distinguished support -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform World extended)

variable {d : ℕ} {X : Type} [MeasurableSpace X]

def Base (μ : Measure (Full d X)) : Prop :=
  ∀ u : Node d, RelativeTo μ (coordinate X u) (field X {v | ¬ u ≤ v}) (field X (Iio u))

abbrev slab {I : Type} (Y : Type) [MeasurableSpace Y]
    (p : I → Node d) (u : Node d) := field Y {v | p v ≤ u}

abbrev past {I : Type} (Y : Type) [MeasurableSpace Y]
    (p : I → Node d) (u : Node d) := field Y {v | p v < u}

abbrev rest {I : Type} (Y : Type) [MeasurableSpace Y]
    (p : I → Node d) (u : Node d) := field Y {v | ¬ u ≤ p v}

section
variable {I Y : Type} [MeasurableSpace Y] {u v : Node d} {p : I → Node d}

theorem slab_mono (h : u ≤ v) : slab Y p u ≤ slab Y p v :=
  iSup_le fun i => iSup_le fun hi => le_localField _ (show p i ≤ v from le_trans hi h)

theorem slab_below : past Y p u ≤ slab Y p u :=
  iSup_le fun i => iSup_le fun hi => le_localField _ (show p i ≤ u from (show p i < u from hi).le)

theorem past_rest : past Y p u ≤ rest Y p u :=
  iSup_le fun i => iSup_le fun hi =>
    le_localField _ (show ¬ u ≤ p i from (show p i < u from hi).not_ge)

theorem slab_rest (h : ¬ u ≤ v) : slab Y p v ≤ rest Y p u :=
  iSup_le fun i => iSup_le fun hi =>
    le_localField _ (show ¬ u ≤ p i from fun he => h (le_trans he hi))

theorem slab_lower (Y : Type) [MeasurableSpace Y] (p : I → Node d)
    (x : Fin d → ℕ) (j : Face d) :
    Graph.lower (fun i => slab Y p (cell x i)) j = past Y p (cell x j) := by
  apply le_antisymm
  · exact iSup_le fun i => iSup_le fun hi => iSup_le fun v => iSup_le fun hv =>
      le_localField (coordinate Y) (show v ∈ {v | p v < cell x j} from
        lt_of_le_of_lt hv (cell_lt hi))
  refine iSup_le fun v => iSup_le fun hv => ?_
  have ht : p v < cell x j := hv
  have hi : support (p v) < j := by
    have he := support_strict ht
    rwa [support_cell] at he
  refine le_iSup₂_of_le (support (p v)) hi ?_
  exact le_localField (coordinate Y)
    (show v ∈ {i | p i ≤ cell x (support (p v))} from (cell_of_le ht.le).ge)

end

theorem slab_split {I : Type} (Y : Type) [MeasurableSpace Y] (p : I → Node d) (u : Node d) :
    slab Y p u = field Y {v | p v = u} ⊔ past Y p u := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    rcases (show p i ≤ u from hi).eq_or_lt with h|h
    · exact (le_localField (coordinate Y) (show i ∈ {v | p v = u} from h)).trans le_sup_left
    exact (le_localField (coordinate Y) (show i ∈ {v | p v < u} from h)).trans le_sup_right
  · exact sup_le (iSup_le fun i => iSup_le fun hi =>
      le_localField (coordinate Y) (show i ∈ {v | p v ≤ u} from (show p i = u from hi).le)) slab_below

theorem auxiliary_slab (u : Node d) :
    RelativeTo (noise (Node d)) (slab unitInterval active u)
      (rest unitInterval active u) (past unitInterval active u) := by
  have hd : Disjoint {i | active i = u} {i | ¬ u ≤ active i} :=
    disjoint_left.mpr fun _ he hh => hh (show u = active _ from Eq.symm he).le
  exact relative_of_innovation (Graph.Hierarchy.field_le _ _) (Graph.Hierarchy.field_le _ _)
    past_rest (indep_iSup_of_disjoint Independent.factor_le (independent_fields _) hd)
    (slab_split _ _ _).le

variable {μ : Measure (Full d X)} [IsProbabilityMeasure μ]

theorem Base.slab_relative (h : Base μ) (u : Node d) :
    RelativeTo μ (slab X id u) (rest X id u) (past X id u) := by
  have ht : slab X id u = coordinate X u ⊔ past X id u := by
    rw [slab_split]
    simp [field,localField]
  have hm := Graph.Hierarchy.field_le X {i | ¬ u ≤ i}
  have he := (h u).expose_from hm (measurable_pi_apply u).comap_le
    (past_rest (p := id) (u := u)) le_sup_right (past_rest (p := id) (u := u))
  rw [sup_idem] at he
  rw [ht]
  exact he.symm hm (sup_le (measurable_pi_apply u).comap_le (Graph.Hierarchy.field_le _ _))
    (past_rest (p := id) (u := u))

end Szemeredi.Seeds.Grid
