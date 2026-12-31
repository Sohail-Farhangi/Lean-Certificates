module

public import PCoeff.DescentPaid
public import PCoeff.WardRead
public import PCoeff.FlagLinear

/-! # Limits with a distinguished narrow set -/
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

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

variable {D E : ℕ → ℝ} {W Z : ℕ → Fin k → ℝ}


structure Approach (S : Finset (Fin k)) (q : Rows (Fin k)) (z : Fin k → ℝ)
    (D E : ℕ → ℝ) (W Z : ℕ → Fin k → ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < D n
  widths : ∀ᶠ n in atTop, ∀ i, 0 ≤ W n i
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, E n ≤ ε * D n
  tight : ∀ j ∈ S, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, W n j ≤ ε * D n
  big : ∀ m ∉ S, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * D n ≤ W n m
  lim : Tendsto Z atTop (𝓝 z)
  legal : ∀ᶠ n in atTop, Licensed (D n) (E n) q (W n) (Z n)

def Germ (S : Finset (Fin k)) (q : Rows (Fin k)) (z : Fin k → ℝ) :=
  ∃ D E W Z, Approach S q z D E W Z

theorem Approach.data (h : Approach S q z D E W Z) : q.Valid ∧ z ∈ cone q :=
  ⟨h.legal.exists.choose_spec.data.1,
    (cone_closed q).mem_of_tendsto h.lim (h.legal.mono (fun _ hn ↦ hn.data.2))⟩

theorem Germ.data (h : Germ S q z) : q.Valid ∧ z ∈ cone q := by
  obtain ⟨_,_,_,_,hh⟩ := h
  exact hh.data

def Armed (S : Finset (Fin k)) (q : Rows (Fin k)) (z : Fin k → ℝ) :=
  (0 < ∑ i, z i → ∃ i ∈ S, Terminal q.bottom i) ∧
  ((∑ i, z i) < 0 → ∃ i ∈ S, Terminal q.top i)

def Wild (S : Finset (Fin k)) (z : Fin k → ℝ) :=
  ∀ l : List (Arrow (Fin k)), (∀ e ∈ l, e.winner ∈ S ∧ e.loser ∈ S) →
    ∑ i, (product ℝ l *ᵥ z) i ≠ 0

theorem Wild.sum (h : Wild S z) : ∑ i, z i ≠ 0 := by
  simpa [product] using h [] (by simp)

theorem Wild.back (h : Wild S z) (hw : e.winner ∈ S) (hl : e.loser ∈ S) :
    Wild S (e.matrix ℝ *ᵥ z) := by
  intro l hh
  rw [mulVec_mulVec]
  have ht := h (l++[e]) (by
    intro a ha
    simp at ha
    rcases ha with ha|rfl
    · exact hh _ ha
    exact ⟨hw,hl⟩)
  simpa [product_append,product] using ht

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
