module
public import IET.ReturnGeometry

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology Interval
namespace IET.Return
open scoped Classical

variable {B : Set ℝ} {l r x : ℝ} {p q : ℝ × ℝ}

def cell (p : ℝ × ℝ) := Ioo p.1 p.2

structure Gap (l r : ℝ) (B : Set ℝ) (p : ℝ × ℝ) : Prop where
  lo : l ≤ p.1
  hi : p.2 ≤ r
  lt : p.1 < p.2
  left : p.1 ∈ insert l (insert r B)
  right : p.2 ∈ insert l (insert r B)
  avoids : ∀ x ∈ cell p, x ∉ B

theorem Gap.subset (h : Gap l r B p) : cell p ⊆ Ioo l r :=
  Ioo_subset_Ioo h.lo h.hi

theorem Gap.miss (h : Gap l r B p) (hx : x ∈ cell p) : x ∉ insert l (insert r B) := by
  have hx' := h.subset hx
  simp only [mem_insert_iff, not_or]
  exact ⟨hx'.1.ne', hx'.2.ne, h.avoids x hx⟩

theorem Gap.pairwise (hp : Gap l r B p) (hq : Gap l r B q) (hne : p ≠ q) :
    Disjoint (cell p) (cell q) := by
  apply disjoint_left.mpr
  intro x hx hy
  apply hne
  apply Prod.ext
  · rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact (hp.miss ⟨h, hy.1.trans hx.2⟩ hq.left).elim
    · exact h
    · exact (hq.miss ⟨h, hx.1.trans hy.2⟩ hp.left).elim
  · rcases lt_trichotomy p.2 q.2 with h | h | h
    · exact (hq.miss ⟨hy.1.trans hx.2, h⟩ hp.right).elim
    · exact h
    · exact (hp.miss ⟨hx.1.trans hy.2, h⟩ hq.right).elim

theorem gap_of_notMem (hB : B.Finite) (hx : x ∈ Ioo l r) (he : x ∉ B) :
    ∃ p, Gap l r B p ∧ x ∈ cell p := by
  let S := insert l (insert r B)
  have hS : S.Finite := (hB.insert _).insert _
  have hl : l ∈ S ∩ Iio x := ⟨mem_insert _ _,hx.1⟩
  have hr : r ∈ S ∩ Ioi x := ⟨Or.inr (mem_insert _ _),hx.2⟩
  obtain ⟨u,hu,hu'⟩ := Set.exists_max_image _ id (hS.inter_of_left (Iio x)) ⟨l,hl⟩
  obtain ⟨v,hv,hv'⟩ := Set.exists_min_image _ id (hS.inter_of_left (Ioi x)) ⟨r,hr⟩
  have hux : u < x := hu.2
  have hxv : x < v := hv.2
  refine ⟨(u,v), ⟨hu' l hl, hv' r hr, hux.trans hxv, hu.1, hv.1, ?_⟩, hux,hxv⟩
  intro y hy hby
  have hs : y ∈ S := Or.inr (Or.inr hby)
  rcases lt_trichotomy y x with h | h | h
  · exact hy.1.not_ge (hu' y ⟨hs,h⟩)
  · exact he (h ▸ hby)
  · exact hy.2.not_ge (hv' y ⟨hs,h⟩)

theorem gaps (hB : B.Finite) (l r : ℝ) :
    ∃ P : Finset (ℝ × ℝ), P.card ≤ (B.ncard + 2)^2 ∧
      ∀ p, p ∈ P ↔ Gap l r B p := by
  let S := insert l (insert r B)
  have hS : S.Finite := (hB.insert _).insert _
  let U := {p | Gap l r B p}
  have hs : U ⊆ S ×ˢ S := fun _ h => ⟨h.left,h.right⟩
  have hU := (hS.prod hS).subset hs
  refine ⟨hU.toFinset, ?_, fun p => hU.mem_toFinset⟩
  rw [← ncard_coe_finset, hU.coe_toFinset]
  have hn : S.ncard ≤ B.ncard + 2 := by
    apply (ncard_insert_le _ _).trans
    have := ncard_insert_le r B
    omega
  refine (ncard_le_ncard hs (hS.prod hS)).trans ?_
  rw [ncard_prod, sq]
  exact Nat.mul_le_mul hn hn

end IET.Return
