module

public import PMix.CollisionCompare

/-! # A deterministic displacement bound rules out excessive agreement -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable {E : Set C.Points} {L k : ℝ} {p q : C.Pair}

def Displaced (E : Set C.Points) (L a k b : ℝ) :=
  ∀ (i : Fin (n+1)) (u v : ℝ), 0 ≤ u → u+L ≤ B.r i → 0 ≤ v → v+L ≤ B.r i →
    b < |u-v| → |u-v| < 4*a → 2*k ≤ volume.real (C.misfit E i L u v)

theorem fits_above {x : C.Points} (hx : x ∉ C.collar L) {d : ℝ} (hd : d ∈ Icc 0 L) :
    0 ≤ C.ht x + d ∧ C.ht x + d + L ≤ B.r (C.label x) := by
  have hh : C.ht x + 2*L ≤ B.r (C.label x) := le_of_not_gt hx
  exact ⟨add_nonneg (C.ht_in x).1 hd.1, by linarith [hd.2]⟩

theorem force_close (he : C.Layer E) (hp : p ∈ C.safe E L k)
    (hq : q ∈ C.safe E L k) {a b : ℝ} (ha : 2*a ≤ L) (h : C.Near p q a)
    (hd : C.Displaced E L a k b) : |C.dy p-C.dy q| ≤ b := by
  obtain ⟨hi,hj,hx,hy⟩ := h
  let d := max (C.ht p.1) (C.ht q.1) - C.ht p.1
  let f := max (C.ht p.1) (C.ht q.1) - C.ht q.1
  have hu : d ∈ Icc 0 L :=
    ⟨sub_nonneg.mpr (le_max_left _ _),sub_le_iff_le_add.mpr
      (max_le (by linarith [abs_lt.mp hx]) (by linarith [abs_lt.mp hx]))⟩
  have hv : f ∈ Icc 0 L :=
    ⟨sub_nonneg.mpr (le_max_right _ _),sub_le_iff_le_add.mpr
      (max_le (by linarith [abs_lt.mp hx]) (by linarith [abs_lt.mp hx]))⟩
  have heq : C.ht p.1 + d = C.ht q.1 + f := by unfold d f; ring
  have hh := C.compare_segments he hp hq hi hj hu hv heq
  have hp' := C.fits_above hp.2.1 hu
  have hq' := C.fits_above hq.2.1 hv
  rw [← hj] at hq'
  have hδ : C.dy p-C.dy q = C.ht p.2 + d - (C.ht q.2+f) := by
    change C.ht p.2 - C.ht p.1 - (C.ht q.2 - C.ht q.1) = _
    linarith
  rw [hδ]
  by_contra! hne
  exact hh.not_ge (hd _ _ _ hp'.1 hp'.2 hq'.1 hq'.2 hne
    (abs_lt.mpr (by constructor <;> linarith [abs_lt.mp hx,abs_lt.mp hy])))

end PMix.Sectors.Board.Rows
