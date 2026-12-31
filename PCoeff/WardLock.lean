module

public import PCoeff.WardRead
public import PCoeff.WardDual

/-! # How an auxiliary victory locks the two marked labels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}


theorem PairFan.lock (L : PairFan q i j w) (h : Step p e q) (hp : p.Valid)
    (hs : WidthStep e x Y) (hw : d ≤ Y w) (hi : d ≤ Y i)
    (ht : e.side = .top) (hj : e.winner = j) (ha : q.top = A++[i,w,j]) :
    Wards p x i w d := by
  have hx := (h.width_iff.mp hs).1
  have hq := h.valid hp
  obtain ⟨B,hb⟩ := L.bottom
  have h₁ := hq.1
  have h₂ := hq.2.1
  rw [ha] at h₁
  rw [hb] at h₂
  have hc : tip q.top Y i = position q.top Y w := by
    rw [ha]; exact link_of_split h₁ Y
  have hd : tip q.bottom Y w = position q.bottom Y i := by
    rw [hb]; exact link_of_split h₂ Y
  have he := win_post h hp hs
  rw [ht,hj,Rows.winning] at he
  have hv : Ward q.bottom q.top Y i d := Ward.of_link (hq.losing .top)
    (hq.winning .top) hx hd hw he L.ne'.symm
  have hv' : Ward (q.losing e.side) (q.winning e.side) Y i d := by rw [ht]; exact hv
  have hr := hv'.lose h hp hs hi
  have hg := lose_pre h hp hs
  have H := h.cuts hp hs
  have hu (n : Fin k) := H.win n
  rw [ht,Rows.losing] at hg
  rw [ht,Rows.losing,Rows.winning] at hr
  have ht' : tip p.top x i = position p.top x w := by
    have h₃ := hu i
    have h₄ := hu w
    rw [ht,Rows.winning,Rows.winning] at h₃ h₄
    rw [tip,← h₃,← h₄,← hs.2.2.2 _ (by rw [hj]; exact L.ne)]
    exact hc
  have hn : e.loser ≠ i :=
    fun hn ↦ ((L.back h hp).resolve_left (fun h' ↦ h'.1 hj)).2 (Or.inl ⟨ht,hn⟩)
  have hu' := hi.trans (width_le hs i)
  exact ⟨hw.trans (width_le hs w),hu',Ward.of_link (hp.winning .top) (hp.losing .top)
    hs.1 ht' hu' hg hn,hr⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
