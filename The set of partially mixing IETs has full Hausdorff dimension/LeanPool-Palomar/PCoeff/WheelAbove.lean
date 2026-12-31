module

public import PCoeff.WheelLock

/-! # A top victory either retains the wheel or protects both marks -/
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

theorem above (H : Orbit q z i w) (h : Step p e q) (hp : p.Valid)
    (hz : e.matrix ℝ *ᵥ z ∈ cone p) (hs : WidthStep e x Y)
    (hw : d ≤ Y w) (hi : d ≤ Y i) (ht : e.side = .top) :
    (e.winner = w ∧ Orbit p (e.matrix ℝ *ᵥ z) i w) ∨
      (¬ faced e i w ∧ Wards p x i w d) := by
  obtain ⟨U,B,P,Q,hu,hb,hl,hP⟩ := H
  have hn := (h.valid hp).1
  rw [hu] at hn
  have hg : ∑ m, z m ≤ 0 := by
    rw [← (signed h hp z).lose_tail,ht,Rows.losing]
    exact neg_nonneg.mp (hz.2 _)
  by_cases ha : P = []
  · subst P
    left
    obtain ⟨σ,a,b⟩ := e
    change σ = Side.top at ht
    subst σ
    obtain ⟨hab,A,D,E,hD,hE,rfl,hq⟩ := h
    change q = ⟨A ++ [a],D ++ a::b::E⟩ at hq
    rw [hq] at hu hb
    have he : a = w := last_eq (A:=A) (B:=U++i::Q) (by simpa using hu)
    subst a
    change w ≠ b at hab
    have hc : w ∉ b::E := by simp [hab,hE]
    change D ++ w::b::E = B ++ [w,i] at hb
    obtain ⟨_,_,hf⟩ := (List.append_cons_inj_of_notMem hD hc).mp hb
    obtain ⟨rfl,rfl⟩ := List.cons.inj hf
    refine ⟨rfl,U,B,[],Q,hu,hb,hl.change ?_,by simp⟩
    exact fun m hm ↦ (Arrow.mul_other _ _ (distinct hn hm).2).symm
  have hq : Q = [] := by
    by_contra hh
    exact (hl P Q rfl ha hh).not_ge ((hP ha).trans hg)
  subst Q
  have hw' : e.winner ∈ P := by
    obtain ⟨D,hD⟩ := winner_end h
    rw [ht,Rows.winning,hu] at hD
    obtain ⟨o,ho⟩ : ∃ o, o ∈ P := by cases P <;> simp_all
    obtain ⟨j,E,hE⟩ := terminal_of ho
    rw [hE] at hD ⊢
    have he : e.winner = j := last_eq (A:=D) (B:=U++i::w::E) (by simpa using hD.symm)
    simp [he]
  obtain ⟨hi',hw''⟩ := distinct hn (show e.winner ∈ P++[] by simpa)
  have hj : e.loser ≠ i := by
    intro he
    have hs' := linked h hp hs
    rw [ht,Rows.losing,he] at hs'
    have hh := (h.valid hp).2.1
    rw [hb] at hh hs'
    exact hw'' ((show Whole (B++[w,i]) from by
      rw [← hb]; exact (h.valid hp).losing .top).unique (h.width_iff.mp hs).1
      (hs'.trans (link_of_split hh Y).symm))
  exact Or.inr ⟨by simp [faced,ht,hj],lock h hp hs hw hi ht hw'' hi' hj hu hb⟩

end Wheel

end Strand

end Hinge

end Prism
end PMix.Fixed
