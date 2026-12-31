module

public import PCoeff.MosaicEnds
public import PCoeff.EdgeConserve

/-! # One long last-top, first-bottom interval and its short shifts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}


structure Rail (p : Rows (Fin k)) (w : Fin k) : Prop where
  ok : p.Valid
  top : ∃ A, p.top = A++[w]
  bottom : ∃ B, p.bottom = w::B

def turn (p : Rows (Fin k)) (x v : Fin k → ℝ) (d : ℝ) (i : Fin k) (a : ℝ) :=
  Match p x (v + atom i) (position p.top x i + a) (position p.bottom x i + a - d)

theorem right_bound (hp : p.Valid) (hx : ∀ i, 0 < x i) (i : Fin k) :
    position p.bottom x i < ∑ j, x j := by
  exact (piece_subset_base hp.2.1 (fun j ↦ (hp.2.2 j).2) hx i
    (show position p.bottom x i ∈ piece p.bottom x i from
      ⟨le_rfl,lt_add_of_pos_right _ (hx i)⟩)).2

theorem Rail.last_eq (h : Rail p w) (x : Fin k → ℝ) :
    position p.top x w + x w = ∑ j, x j := by
  obtain ⟨A,ht⟩ := h.top
  have hn := h.ok.1
  rw [ht] at hn
  have hw : w ∉ A := fun hw ↦ hn.disjoint hw (by simp)
  rw [← spanLen_full h.ok.1 (fun j ↦ (h.ok.2.2 j).1) x,ht,spanLen_append,position_at _ _ hw]
  simp [spanLen]

theorem Rail.start_eq (h : Rail p w) (x : Fin k → ℝ) :
    position p.bottom x w = 0 := by
  obtain ⟨B,hb⟩ := h.bottom
  simp [hb,position]

theorem Rail.bottom_le (h : Rail p w) (hx : ∀ i, 0 < x i) (hi : i ≠ w) :
    x w ≤ position p.bottom x i := by
  obtain ⟨B,hb⟩ := h.bottom
  simp only [hb,position,hi,↓reduceIte]
  exact le_add_of_nonneg_right (position_nonneg _ _ hx)

theorem Rail.top_le (h : Rail p w) (hx : ∀ i, 0 < x i) (i) :
    position p.top x i ≤ position p.top x w := by
  by_contra! he
  have hi : position p.top x i ∈ piece p.top x i := ⟨le_rfl,lt_add_of_pos_right _ (hx i)⟩
  have ht := (piece_subset_base h.ok.1 (fun j ↦ (h.ok.2.2 j).1) hx _ hi).2
  rw [← h.last_eq x] at ht
  have hw : position p.top x i ∈ piece p.top x w := ⟨he.le,ht⟩
  exact he.ne (congrArg (position p.top x)
    (piece_unique hx hw hi (h.ok.2.2 w).1 (h.ok.2.2 i).1))

end Mosaic

end PMix.Fixed
