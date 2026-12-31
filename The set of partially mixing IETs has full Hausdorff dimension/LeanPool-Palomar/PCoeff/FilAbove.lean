module

public import PCoeff.FilDuo

/-! # The only possible last win by the narrow letter is free -/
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


theorem short_end (h : A ++ i::j::C = B ++ [w,j]) (hn : (A ++ i::j::C).Nodup) :
    i = w := by
  induction C using List.reverseRecOn with
  | nil =>
    exact last_eq (List.append_inj' (show (A++[i])++[j] = (B++[w])++[j]
      by simpa using h) rfl).1
  | append_singleton C a _ =>
    rw [← List.cons_append,← List.cons_append,← List.append_assoc] at hn h
    have ha := last_eq (A:=A++i::j::C) (B:=B++[w]) (a:=a) (b:=j) (by simpa using h)
    exact (hn.disjoint (List.mem_append_right A (by simp : j ∈ i::j::C)) (by simp [ha])).elim

theorem PairFan.above_alt (L : PairFan q i j w) (h : Step p e q)
    (hp : p.Valid) (hs : e.side = Side.top) :
    e.winner ≠ j ∧ PairFan p i j w ∨ e.winner = j ∧ ¬ faced e i w := by
  obtain ⟨B,hb⟩ := L.bottom
  obtain ⟨U,hu⟩ := L.top
  have hn := (h.valid hp).2.1
  obtain ⟨σ,a,b⟩ := e
  change σ = Side.top at hs
  subst σ
  obtain ⟨hab,A,D,E,hD,hE,rfl,hq⟩ := h
  change q = ⟨A ++ [a],D ++ a::b::E⟩ at hq
  rw [hq] at hn hb hu
  change D ++ a::b::E = B ++ [w,i] at hb
  change a ≠ b at hab
  rcases hu with ht|ht
  · have ha : a = w := last_eq (A:=A) (B:=U++[i,j]) (by simpa using ht)
    subst a
    have hc : w ∉ b::E := by simp [hab,hE]
    obtain ⟨_,_,he⟩ := (List.append_cons_inj_of_notMem hD hc).mp hb
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact Or.inl ⟨L.ne',L.ne,L.ne',L.iw,⟨B,hb⟩,U,Or.inl ht⟩
  have ha : a = j := last_eq (A:=A) (B:=U++[i,w]) (by simpa using ht)
  subst a
  refine Or.inr ⟨rfl,?_⟩
  have he : b ≠ i := by
    intro he
    subst b
    exact L.ne'.symm (short_end hb hn)
  simp [faced,he]

end Strand

end Hinge

end Prism
end PMix.Fixed
