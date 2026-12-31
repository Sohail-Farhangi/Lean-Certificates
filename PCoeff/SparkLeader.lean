module

public import PCoeff.SparkPrevious

/-! # A significant main transition away from the compact cloud -/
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


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Spark
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Riding.Ports
variable {ε : ℝ}


theorem leader (hp : Solitary p)
    (h : End p i B C) (hn : C ≠ []) (hx : ∀ j, 0 < x j) (hz : z ∈ cone p)
    (ha : (x,z) ∈ Axis.key p i C u) (hD : 0 ≤ D)
    (hc : (x,z) ∉ Cavity.compacted p i ((1+2*cloudCost k D)*u)) :
    ∃ j, Riding.Ports.Principal p x z i j B C (u*(height p z ⬝ᵥ x)) ∧
      cloudCost k D * (u*(height p z ⬝ᵥ x)) < height p z i * spanLen C x := by
  obtain ⟨ht,hd,hw,_,hl⟩ := ha
  have H : Deal p x z i B C (u*(height p z ⬝ᵥ x)) :=
    ⟨h,hx,hz,by linarith only [hd,hw],hl⟩
  have h₀ := H.positive
  have hs := slack_pos k
  have h₁ : cloudCost k D * (u*(height p z ⬝ᵥ x)) < height p z i * spanLen C x := by
    by_contra! he
    exact hc (H.small_envelope hp hn ht rfl (by unfold cloudCost; positivity) he)
  unfold cloudCost at h₁
  have h₂ : 4*k*(u*(height p z ⬝ᵥ x)) < spanLen C x * PMix.Zip.L p z i := by
    rw [height_roof,PMix.Zip.roof] at h₁
    linarith only [h₁,H.winner,mul_nonneg (mul_nonneg hD hs.le) h₀]
  obtain ⟨j,hj,hj',h₃,h₄⟩ := H.select hp h₂
  have H' : Riding.Ports.Principal p x z i j B C (u*(height p z ⬝ᵥ x)) :=
    ⟨H,hp,ht,hj,hj',h₃,h₄⟩
  exact ⟨j,H',h₁⟩

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
