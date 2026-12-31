module

public import PCoeff.Schedule
public import PMix.Avoids

/-! # Free sites carrying the normalized tilted dictionary law -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}


structure Free (G : Gauge α) (p : ℝ) (ι : Type) [Fintype ι] where
  P : Dictionary ι
  len : ℕ
  pos : 0 < len
  word : ι → Word α len
  inj : Function.Injective word
  price : ∀ i, P.free i ≤ G.wt p (word i)

variable (F : Free G p ι)

def Free.site : Site α where
  letters := ι
  R := ⟨F.P.free,fun i ↦ (F.P.pos i).le,F.P.total⟩
  len := F.len
  pos := F.pos
  word := F.word
  inj := F.inj

def dictionary (G : Gauge α) (p : ℝ) (s : Finset (Word α n))
    (hn : 0 < n) (h : 1 < ∑ w ∈ s, G.wt p w) : Free G p s := by
  let B := ∑ w ∈ s, G.wt p w
  have hb : 0 < B := zero_lt_one.trans h
  have hs : s.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at h
    exact zero_le_one.not_gt h
  refine ⟨⟨fun i ↦ G.wt p i.val / B,fun i ↦ div_pos (G.wt_pos _ _) hb,?_,
    ⟨_,hs.choose_spec⟩⟩,n,hn,Subtype.val,Subtype.val_injective,?_⟩
  · rw [← Finset.sum_div,Finset.sum_coe_sort s (G.wt p)]
    exact div_self hb.ne'
  exact fun i ↦ div_le_self (G.wt_pos _ _).le h.le

end Plant


end Radial

end PMix.Fixed
