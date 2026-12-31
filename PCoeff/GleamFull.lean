module

public import PCoeff.GleamMain
public import PCoeff.GleamBeam
public import PCoeff.GleamSuspends

/-! # The trimmed event occupies the whole limiting profile -/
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

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}


theorem lamp_full (L : Fan p i j w) (hδ : 0 < δ) {a u : ℕ → ℝ}
    (hc : Corner atTop a u) :
    ∀ᵐ y ∂volume, ∀ᶠ t in atTop, y ∈ jewel p i j w →
      inflate i j w (a t) (u t) y ∈ lamp p i j w δ (u t) := by
  filter_upwards [generic_pair i w,hc.settles L] with ⟨x,z⟩ hz hs
  by_cases h : (x,z) ∈ jewel p i j w
  · have ho : opening p i w z := h.2.1
    have hi := (ho.sign L).1.lt_of_ne hz.1.symm

    filter_upwards [hs,hc.main L hδ h.1 hi,hc.suspends L ho hz.1 hz.2] with t ht hm hr _
    let X := stretch j w (a t) (u t) x
    let Z := pinch i w (u t / a t) z
    have h₀ : (X,Z) ∈ crystal p i j w (a t) (u t) := ht.mpr h
    have hh : Cavity.Shard p i j w (a t) (u t) X Z := h₀.1
    have he : z i = height p Z w := by simp [L.toLoop.height_w,Z,pinch_at]
    change (X,Z) ∈ lamp p i j w δ (u t)
    refine ⟨⟨hh.positive,h₀.2⟩,⟨⟨⟨hh.cheap,hm.1,?_,?_⟩,hr.1,?_,hm.2.1⟩,
      hm.2.2.1,hh.unit⟩,hh.wide⟩
    · rw [he] at hm
      exact hm.2.2.2.1
    · rw [he] at hm
      exact hm.2.2.2.2
    rw [he] at hr
    exact hr.2
  exact Eventually.of_forall fun _ hy ↦ (h hy).elim

end Strand

end Hinge

end Prism
end PMix.Fixed
