module

public import PCoeff.DeckSuffix
public import PCoeff.PrismIncident
public import PCoeff.InkMask

/-! # At either terminal a pure power forces one sign -/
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

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}

namespace Deck
open RankBand Tide

open Harbor Flint
variable {n₀ : ℕ} {F₁ : ℝ}


theorem terminal_zero (ht : Terminal A i) (hn : A.Nodup) (hj : j ∈ A) :
    position A (Pi.single i 1 : Space k) j = 0 := by
  obtain ⟨B,rfl⟩ := ht
  by_cases he : i = j
  · subst j
    rw [suffix_position hn]
    exact (Ink.blank (fun m hm ↦ by
      have hm' : m ≠ i := fun hh ↦ hn.disjoint hm (by simp [hh])
      simp [hm'])).1
  exact Pairs.before_last hn hj he

theorem power_sign (hp : p.Valid) (ht : Terminal p.top i ∨ Terminal p.bottom i)
    (hm : multiple p f i) : Signed p f := by
  obtain ⟨n,hn,he⟩ := hm
  change height p f = (n:ℝ) • height p (Pi.single i 1) at he
  have hx (j) : 0 ≤ (Pi.single i 1 : Space k) j := by by_cases h : j = i <;> simp [h]
  rcases ht with ht|ht
  · right
    intro j
    rw [he,Pi.smul_apply,smul_eq_mul,height_eq,Suspend.up,dn,terminal_zero ht hp.1 (hp.2.2 j).1,
      zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (Shape.pos0 _ hx _))
  left
  intro j
  rw [he,Pi.smul_apply,smul_eq_mul,height_eq,dn,terminal_zero ht hp.2.1 (hp.2.2 j).2,
    neg_zero,add_zero]
  exact mul_nonneg (by positivity) (Shape.pos0 _ hx _)

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
