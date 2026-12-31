module

public import PCoeff.StrandRewind

/-! # The direction of the last step fixes the sign of the suspension sum -/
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


theorem last_sign (h : Step p e q) (hp : p.Valid) (hz : e.matrix ℝ *ᵥ z ∈ cone p)
    (hne : e.winner ≠ w) :
    (q.top = A ++ [w] → 0 ≤ ∑ j, z j) ∧ (q.bottom = A ++ [w] → ∑ j, z j ≤ 0) := by
  have hh := (signed h hp z).lose_tail
  obtain ⟨σ,v,i⟩ := e
  obtain ⟨_,U,B,C,_,_,_,hq⟩ := h
  subst q
  change v ≠ w at hne
  rw [← hh]
  cases σ
  · exact ⟨fun he ↦ (hne (last_eq (A:=U) he)).elim,fun _ ↦ neg_nonneg.mp (hz.2 i)⟩
  exact ⟨fun _ ↦ hz.1 i,fun he ↦ (hne (last_eq (A:=U) he)).elim⟩

theorem onset (h : Walk p l q) (hp : p.Valid) (hz : z ∈ cone p)
    (hl : l ≠ []) (hi : Initial l w) (A : List (Fin k)) :
    (q.top = A ++ [w] → 0 ≤ ∑ j, undo l z j) ∧
      (q.bottom = A ++ [w] → ∑ j, undo l z j ≤ 0) := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton M e _ =>
    obtain ⟨r,hr,hs⟩ := reverse_split h
    cases hs with
    | cons he ht =>
      cases ht
      apply last_sign he (hr.valid hp) _ (hi M e rfl)
      have hh : Walk r [e] q := .cons he (.nil _)
      have ha := cancel hh (undo M z)
      rw [show product ℝ [e] = e.matrix ℝ by simp [product]] at ha
      rw [undo_append hr hh,ha]
      exact undo_cone hr hp hz

end Strand

end Hinge

end Prism
end PMix.Fixed
