module

public import PCoeff.WardLose

/-! # Reading the predecessor and winner in the initial fan pattern -/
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


theorem link_of_split (hn : (A ++ i::j::B).Nodup) (x : Fin k → ℝ) :
    tip (A ++ i::j::B) x i = position (A ++ i::j::B) x j := by
  rw [tip,suffix_position hn]
  rw [show A ++ i::j::B = (A++[i])++j::B by simp] at hn ⊢
  rw [suffix_position hn,spanLen_append]
  simp [spanLen]

theorem winner_end (h : Step p e q) : Terminal (q.winning e.side) e.winner := by
  obtain ⟨σ,a,b⟩ := e
  obtain ⟨_,U,V,W,_,_,_,rfl⟩ := h
  exact ⟨U,winning_orient ..⟩

theorem PairFan.alternatives (L : PairFan q i j w) (h : Step p e q) :
    e.winner = i ∨ e.winner = w ∨
    e.side = .top ∧ e.winner = j ∧ ∃ A, q.top = A++[i,w,j] := by
  obtain ⟨U,hu⟩ := winner_end h
  cases ht : e.side
  · rw [ht,Rows.winning] at hu
    obtain ⟨A,ha|ha⟩ := L.top
    · exact Or.inr (Or.inl (last_eq (A:=U) (B:=A++[i,j]) (by simpa using hu.symm.trans ha)))
    exact Or.inr (Or.inr ⟨rfl,last_eq (A:=U) (B:=A++[i,w]) (by simpa using hu.symm.trans ha),A,ha⟩)
  obtain ⟨B,hb⟩ := L.bottom
  rw [ht,Rows.winning] at hu
  exact Or.inl (last_eq (A:=U) (B:=B++[w]) (by simpa using hu.symm.trans hb))

end Strand

end Hinge

end Prism
end PMix.Fixed
