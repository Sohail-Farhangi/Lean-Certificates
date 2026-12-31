module

public import PMix.CollisionNet

/-! # Two pairs with the same labels and nearby heights, but different offsets -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable {a r : ℝ} (M : Net a)

def boxCell (i : M.Index n) : Set C.Pair :=
  {p | (C.label p.1,C.label p.2) = i.1 ∧ dist (C.ht p.1,C.ht p.2) i.2.val < a}

def Near (p q : C.Pair) (a : ℝ) := C.label p.1 = C.label q.1 ∧ C.label p.2 = C.label q.2 ∧
    |C.ht p.1 - C.ht q.1| < 2*a ∧ |C.ht p.2 - C.ht q.2| < 2*a

theorem in_cell {i : M.Index n} {p q : C.Pair} (hp : p ∈ C.boxCell M i)
    (hq : q ∈ C.boxCell M i) : C.Near p q a := by
  obtain ⟨hu,hv⟩ := Prod.mk.inj (hp.1.trans hq.1.symm)
  have hh := dist_triangle (C.ht p.1,C.ht p.2) i.2.val (C.ht q.1,C.ht q.2)
  rw [dist_comm i.2.val] at hh
  have ht := hh.trans_lt (add_lt_add hp.2 hq.2)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,← two_mul] at ht
  exact ⟨hu,hv,max_lt_iff.mp ht⟩

theorem near_two [IsFiniteMeasure ν] (hb : ∀ i, B.r i ≤ 1)
    (hm : Isolation.mass ν C.dy r < M.quota n * M.quota n)
    {s : Set C.Pair} (hs : 1/2 ≤ ν.real s) :
    ∃ p ∈ s, ∃ q ∈ s, C.Near p q a ∧ r < |C.dy p - C.dy q| := by
  have hh (p : C.Points) : C.ht p ∈ Icc (0:ℝ) 1 :=
    ⟨(C.ht_in p).1,(C.ht_in p).2.le.trans (hb _)⟩
  have hc : s ⊆ ⋃ i, C.boxCell M i := by
    intro p _
    obtain ⟨z,hz,hd⟩ := M.cover _ _ (hh p.1) (hh p.2)
    exact mem_iUnion.mpr ⟨((C.label p.1,C.label p.2),⟨z,hz⟩),rfl,hd⟩
  obtain ⟨i,p,hp,q,hq,he⟩ := Isolation.separated (M.pos _) hm ((M.cost _).trans_le hs) hc
  exact ⟨p,hp.1,q,hq.1,C.in_cell M hp.2 hq.2,he⟩

end PMix.Sectors.Board.Rows
