module

public import PMix.CollisionPath

/-! # Reaching the base of the next rectangle -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

def Visits (N : ℝ) :=
  ∀ p : C.Points, ∀ i : Fin (n+1), ∃ t ∈ Icc 0 N,
    C.label (C.V.move t p) = i ∧ C.ht (C.V.move t p) = 0

theorem next_base (p : C.Points) (hb : ∀ i, B.r i ≤ 1) :
    ∃ t ∈ Icc (0:ℝ) 1, C.ht (C.V.move t p) = 0 := by
  let t := B.r (C.label p)-C.ht p
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (C.ht_in p).2.le,
    (sub_le_self _ (C.ht_in p).1).trans (hb _)⟩
  refine ⟨t,ht,?_⟩
  let q := C.upMap.base p.val.1
  have h0 : (0:ℝ) ∈ Ico 0 (B.r q.val.1) := ⟨le_rfl,B.band.pos.trans_le (B.large _)⟩
  have he : C.V.move t p = (⟨(q,0),h0⟩ : C.Points) := by
    conv_lhs => arg 2; rw [← C.put_inside p]
    rw [C.up,show p.val.2+t = B.r p.val.1.val.1 + 0 by
        rw [add_zero]; exact add_sub_cancel _ _,C.put_over]
    rw [← C.enter]
    exact C.put_inside (⟨(q,0),h0⟩ : C.Points)
  rw [he]
  rfl

end PMix.Sectors.Board.Rows
