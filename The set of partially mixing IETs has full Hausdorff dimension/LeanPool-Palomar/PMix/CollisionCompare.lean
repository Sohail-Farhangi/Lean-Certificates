module

public import PMix.CollisionInk

/-! # Aligning the first coordinates of two good pairs -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable {E : Set C.Points} {L k : ℝ} {p q : C.Pair}

theorem trace_eq (he : C.Layer E) (hp : p ∈ C.safe E L k)
    {d t : ℝ} (hd : d ∈ Icc 0 L) (ht : t ∈ Ico 0 L)
    (hh : t ∉ C.errors E L p d) :
    C.ink E (C.label p.1) (C.ht p.1 + d + t) ↔
      C.ink E (C.label p.2) (C.ht p.2 + d + t) := by
  have hm : d+t ∈ Ico 0 (2*L) := by
    rw [two_mul]
    exact ⟨add_nonneg hd.1 ht.1,add_lt_add_of_le_of_lt hd.2 ht.2⟩
  rw [add_assoc,add_assoc,← C.ink_at he hp.1 hm,← C.ink_at he hp.2.1 hm]
  exact Classical.byContradiction fun hn ↦ hh ⟨hm,hn⟩

def misfit (E : Set C.Points) (i : Fin (n+1)) (L u v : ℝ) : Set ℝ :=
  {t | t ∈ Ico 0 L ∧ ¬ (C.ink E i (u+t) ↔ C.ink E i (v+t))}

theorem compare_segments (he : C.Layer E) (hp : p ∈ C.safe E L k)
    (hq : q ∈ C.safe E L k) (h₁ : C.label p.1 = C.label q.1)
    (h₂ : C.label p.2 = C.label q.2) {d f : ℝ} (hd : d ∈ Icc 0 L) (hf : f ∈ Icc 0 L)
    (ha : C.ht p.1 + d = C.ht q.1 + f) :
    volume.real (C.misfit E (C.label p.2) L (C.ht p.2+d) (C.ht q.2+f)) < 2*k := by
  have hs : C.misfit E (C.label p.2) L (C.ht p.2+d) (C.ht q.2+f) ⊆
      C.errors E L p d ∪ C.errors E L q f := by
    intro t ht
    by_contra hn
    rw [mem_union,not_or] at hn
    have hu := C.trace_eq he hp hd ht.1 hn.1
    have hv := C.trace_eq he hq hf ht.1 hn.2
    rw [← h₁,← h₂,← ha] at hv
    exact ht.2 (hu.symm.trans hv)
  apply lt_of_le_of_lt ((measureReal_mono hs
    (measure_union_ne_top (C.errors_finite _ _ _ _) (C.errors_finite _ _ _ _))).trans
    (measureReal_union_le _ _))
  rw [C.errors_mass,C.errors_mass,two_mul]
  exact add_lt_add hp.2.2 hq.2.2

end PMix.Sectors.Board.Rows
