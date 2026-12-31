module

public import PCoeff.WheelLift

/-! # A bottom victory rotates the gap following the distinguished label -/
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

namespace Wheel
variable {P Q J : List (Fin k)}

theorem below (H : Orbit q z i w) (h : Step p e q)
    (hp : p.Valid) (hz : e.matrix ℝ *ᵥ z ∈ cone p) (hs : e.side = .bottom) :
    e.winner = i ∧ Orbit p (e.matrix ℝ *ᵥ z) i w := by
  obtain ⟨U,B,P,Q,hu,hb,hl,hP⟩ := H
  have hn := (h.valid hp).1
  rw [hu] at hn
  have hh : 0 ≤ ∑ m, z m := by
    rw [← (signed h hp z).lose_tail,hs,Rows.losing]
    exact hz.1 _
  have hb' : q.bottom = B++[w]++[i] := by simpa using hb
  have hg := gain_sum e z
  obtain ⟨σ,a,b⟩ := e
  change σ = Side.bottom at hs
  subst σ
  obtain ⟨hab,A,D,E,hD,hE,rfl,hq⟩ := h
  change q = ⟨D ++ a::b::E,A ++ [a]⟩ at hq
  rw [hq] at hb' hu hb
  have he : a = i := last_eq (A:=A) (B:=B++[w]) hb'
  subst a
  change i ≠ b at hab
  have hc : i ∉ b::E := by simp [hab,hE]
  change D ++ i::b::E = U ++ i::(Q ++ w::P) at hu
  obtain ⟨rfl,_,he⟩ := (List.append_cons_inj_of_notMem hD hc).mp hu
  have ht (m) (hm : m ∈ P++Q) :
      z m = ((⟨.bottom,i,b⟩ : Arrow (Fin k)).matrix ℝ *ᵥ z) m :=
    (Arrow.mul_other _ _ (distinct hn hm).1).symm
  refine ⟨rfl,?_⟩
  cases Q with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    refine ⟨D,B,[],E,?_,hb,?_,by simp⟩
    · rfl
    simpa using hl.change ht
  | cons j Q =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    refine ⟨D,B,P++[b],Q,?_,hb,?_,fun _ ↦ ?_⟩
    · change D ++ i::((Q ++ w::P) ++ [b]) = _
      simp
    · simpa using hl.change ht
    have hp' : spanLen P z ≤ ∑ m, z m := by
      by_cases he : P = []
      · simpa [he,spanLen] using hh
      exact hP he
    rw [← spanLen_congr (x:=z) (a:=P++[b]) (fun m hm ↦
      ht m (by simp at hm ⊢; tauto)),hg,spanLen_append]
    simpa [spanLen] using hp'

end Wheel

end Strand

end Hinge

end Prism
end PMix.Fixed
