module

public import PMix.BorderArea

/-! # Avoiding the collars preserves the tile, clearance and the marked level -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

namespace Border

theorem clear {a v r W y L : ℝ}
    (hp : p.1 ∈ Ico a (a+v)) (hr : p.2 ∈ Ico 0 r) (hw : v ≤ W) (hr' : r ≤ 1)
    (he : p ∉ rim a v r W y L) (hd : dist p q < L) :
    q.1 ∈ Ico a (a+v) ∧ p.2+2*L ≤ r ∧ q.2+2*L ≤ r ∧ (p.2 < y ↔ q.2 < y) := by
  have hl := (dist_nonneg (x := p) (y := q)).trans_lt hd
  have hx : |p.1-q.1| < L := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (le_max_left _ _) hd
  have hy : |p.2-q.2| < L := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (le_max_right _ _) hd
  have hv : p.2 ∈ Icc (0:ℝ) 1 := ⟨hr.1,hr.2.le.trans hr'⟩
  have hu : p.1 ∈ Icc a (a+W) := ⟨hp.1,hp.2.le.trans (by linarith)⟩
  have ha : a+L < p.1 := lt_of_not_ge fun h ↦
    he (.inl (.inl ⟨⟨by linarith [hp.1],h⟩,hv⟩))
  have hb : p.1 < a+v-L := lt_of_not_ge fun h ↦
    he (.inl (.inr ⟨⟨h,by linarith [hp.2]⟩,hv⟩))
  have hc : p.2 < r-3*L := lt_of_not_ge fun h ↦
    he (.inr (.inl ⟨hu,h,by linarith [hr.2]⟩))
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hy
  refine ⟨⟨by linarith,by linarith⟩,by linarith,by linarith,?_⟩
  constructor
  · intro hs
    exact lt_of_not_ge fun h ↦ he (.inr (.inr ⟨hu,by linarith,by linarith⟩))
  intro hs
  exact lt_of_not_ge fun h ↦ he (.inr (.inr ⟨hu,by linarith,by linarith⟩))

end Border

end PMix.Reversal
