module

public import PMix.LevelIntervals
public import PMix.Extraction

/-! # Disjoint levels with their exact Lebesgue masses -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] [Fintype α] {p q : Rows α}
  {x y : α → ℝ} {l : List (Arrow α)} {i j : α} {k m : ℕ}

theorem Walk.level_interval (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hk : k < (itinerary l i).length) :
    ∃ a : ℝ, level p q x y i k = Ico a (a+y i) := by
  have hy := (h.width_iff.mp hw).1
  have hs : position q.top y i ∈ piece q.top y i :=
    ⟨le_rfl,lt_add_of_pos_right _ (hy i)⟩
  exact ⟨_,h.interval hp hw hs (v := y i) le_rfl hk.le⟩

theorem Walk.level_base (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (i : α) (k : ℕ) : level p q x y i k ⊆ base x := by
  rintro _ ⟨u,hu,rfl⟩
  have hq := h.valid hp
  exact (hp.iet_mapsTo hw.positive).iterate k (h.base_subset hp hw
    (piece_subset_base hq.1 (fun a ↦ (hq.2.2 a).1) (h.width_iff.mp hw).1 i hu))

theorem Walk.level_disjoint (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hk : k < (itinerary l i).length) (hm : m < (itinerary l j).length)
    (hne : (i,k) ≠ (j,m)) : Disjoint (level p q x y i k) (level p q x y j m) := by
  refine disjoint_left.mpr fun t ht ht' ↦ ?_
  have hu := (h.tiling hp hw t).mp (h.level_base hp hw i k ht)
  exact hne (hu.unique (y₁ := (i,k)) (y₂ := (j,m)) ⟨hk,ht⟩ ⟨hm,ht'⟩)

theorem Walk.level_measure (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hx : ∑ a, x a = 1) (hk : k < (itinerary l i).length) :
    μ.real (level p q x y i k) = y i := by
  have hs := h.level_base hp hw i k
  obtain ⟨a,ha⟩ := h.level_interval hp hw hk
  rw [ha,base,hx] at hs
  have hy := (h.width_iff.mp hw).1
  rw [ha,μ,measureReal_def,Measure.restrict_apply measurableSet_Ico,
    inter_eq_self_of_subset_left hs,← measureReal_def,
    Real.volume_real_Ico_of_le (le_add_of_nonneg_right (hy i).le)]
  ring

end PMix.Rauzy
