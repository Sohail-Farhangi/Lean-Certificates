module

public import PCoeff.FilRule
public import PCoeff.HingeFan
public import PCoeff.Predecessor

/-! # A two-state predecessor family -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}


structure PairFan (p : Rows (Fin k)) (i j w : Fin k) : Prop where
  ne : i ≠ j
  ne' : w ≠ j
  iw : i ≠ w
  bottom : ∃ B, p.bottom = B ++ [w,i]
  top : ∃ U, p.top = U ++ [i,j,w] ∨ p.top = U ++ [i,w,j]

theorem duo (L : Fan p i j w) : PairFan p i j w :=
  ⟨L.apart.1,L.apart.2,L.toLoop.ne,L.bottom,by
    obtain ⟨U,hu⟩ := L.tail
    exact ⟨U,Or.inl hu⟩⟩

theorem PairFan.below (L : PairFan q i j w) (h : Step p e q)
    (hs : e.side = Side.bottom) : e.winner ≠ j ∧ PairFan p i j w := by
  obtain ⟨B,hb⟩ := L.bottom
  obtain ⟨U,hu⟩ := L.top
  have hb' : q.bottom = B++[w]++[i] := by simpa using hb
  obtain ⟨σ,a,b⟩ := e
  change σ = Side.bottom at hs
  subst σ
  obtain ⟨hab,A,D,E,hD,hE,rfl,hq⟩ := h
  change q = ⟨D ++ a::b::E,A ++ [a]⟩ at hq
  rw [hq] at hb' hu
  have he : a = i := last_eq (A:=A) (B:=B++[w]) hb'
  subst a
  refine ⟨L.ne,L.ne,L.ne',L.iw,⟨B,?_⟩,⟨U,?_⟩⟩
  · rw [hq] at hb
    exact hb
  change i ≠ b at hab
  have hc : i ∉ b::E := by simp [hab,hE]
  change D ++ i::b::E = U ++ [i,j,w] ∨ D ++ i::b::E = U ++ [i,w,j] at hu
  rcases hu with he|he
  · obtain ⟨rfl,_,hf⟩ := (List.append_cons_inj_of_notMem hD hc).mp he
    obtain ⟨rfl,rfl⟩ := List.cons.inj hf
    exact Or.inr rfl
  obtain ⟨rfl,_,hf⟩ := (List.append_cons_inj_of_notMem hD hc).mp he
  obtain ⟨rfl,rfl⟩ := List.cons.inj hf
  exact Or.inl rfl

end Strand

end Hinge

end Prism
end PMix.Fixed
