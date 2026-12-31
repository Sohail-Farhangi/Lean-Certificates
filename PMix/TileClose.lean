module

public import PMix.TileCaptured
public import PMix.TileHeavy

/-! # Concentration on each label with uniform exceptional mass -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}


variable [Countable K] [IsProbabilityMeasure C.area] {r b d : ℝ} {g : C.Points → ℂ}

theorem tile_close (hz : Tuned z) (hg : IsPhase g)
    (h : Hull.Fixed C.area (action C.V) (C.voice z) g)
    (hd : 0 < d) (hb : 0 < b)
    (hc : C.Captured r (d*b/2) g) (i : Fin (n+1))
    (h₀ : b ≤ C.area.real (C.tile i) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ d ≤ C.area.real (C.tile i ∩ {p | ‖g p-c‖ < r})) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ C.area.real (C.tile i ∩ {p | 3*r ≤ ‖g p-c‖}) < b := by
  rcases lt_or_ge (C.area.real (C.tile i)) b with h₁|h₁
  · exact ⟨1,norm_one,(measureReal_mono inter_subset_left (measure_ne_top _ _)).trans_lt h₁⟩
  obtain ⟨c,hu,hl⟩ := h₀ h₁
  refine ⟨c,hu,?_⟩
  by_contra! hn
  have hm := mul_le_mul hl hn hb.le (hd.le.trans hl)
  exact (not_lt.mpr hm) ((C.captured_error hz hg h hc i c).trans_eq (by ring))

end PMix.Sectors.Board.Rows
