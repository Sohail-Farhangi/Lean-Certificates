module

public import PCoeff.GlowRoom
public import PCoeff.DuskSignal

/-! # Expansion of a small-width set through multiplicative scales -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Glow
variable {N₀ : ℕ}


theorem spread (hb : 0 ≤ b) (hK : 1 ≤ K) (hx : X i ≤ b)
    (he : ∀ a, 0 ≤ a → a ≤ b*K^k → ∀ S : Finset (Fin k), i ∈ S →
      (∀ j ∈ S, X j ≤ a) → (∀ j ∉ S, K*a ≤ X j) → ∀ j, j ∈ S) :
    ∀ j, X j ≤ b*K^k := by
  intro j
  by_contra! h
  let s (n : ℕ) := Finset.univ.filter (fun m ↦ X m ≤ b*K^n)
  have sm (m n) : m ∈ s n ↔ X m ≤ b*K^n := by simp [s]
  have hh (n : ℕ) (hn : n ≤ k) : n+1 ≤ (s n).card := by
    induction n with
    | zero =>
      exact Finset.card_pos.mpr ⟨i,(sm i 0).mpr (by simpa using hx)⟩
    | succ n ih =>
      have h₁ : n ≤ k := Nat.le_of_succ_le hn
      have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK h₁) hb
      have h₃ : b ≤ b*K^n := le_mul_of_one_le_right hb (one_le_pow₀ hK)
      apply Nat.succ_le_of_lt
      apply lt_of_le_of_lt (ih h₁)
      apply Finset.card_lt_card
      constructor
      · intro m hm
        exact (sm _ _).mpr (((sm _ _).mp hm).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (Nat.le_succ _)) hb))
      intro hs
      have hj := he _ (hb.trans h₃) h₂ _ ((sm i n).mpr (hx.trans h₃))
        (fun o ho ↦ (sm o n).mp ho) (fun o ho ↦ ?_) j
      · exact h.not_ge (((sm j n).mp hj).trans h₂)
      have h' : b*K^(n+1) < X o := lt_of_not_ge fun h'' ↦ ho (hs ((sm o _).mpr h''))
      rw [pow_succ',← mul_assoc,mul_comm b K,mul_assoc] at h'
      exact h'.le
  have h' := (hh k le_rfl).trans (Finset.card_le_univ _)
  simp at h'

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
