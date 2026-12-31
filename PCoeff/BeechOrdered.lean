module

public import PCoeff.BeechExclude

/-! # Two qualifying sweeps cannot occur in either order -/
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
namespace Beech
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

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto

open Birch


def threshold (T : Shining π) (N : ℕ) : ℝ := max (Birch.cutoff T) ((7680:ℝ)*Riding.Sound.reach k N)

theorem ordered (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hd : 0 < d) (hd' : d ≤ T.eps) (hk : k < N₀)
    (hu : u ∈ Icc (0:ℝ) (1/40)) (ht : 0 < height T.row z ⬝ᵥ f)
    (hp : Pin H x z f δ) (hD : 0 ≤ D) (hD' : 2*(d/δ) ≤ D)
    (hb : threshold T N₀*u ≤ b) (hc : threshold T N₀*u ≤ c)
    (h : Bower.SequenceAt T (widthMap H x) z d a u N₀ E D t b c i j) :
    False := by
  obtain ⟨q,r,M,l,y,Y,_,h₁,h₂,hl,hw,_,_,_,_,_,_,hb',hc',_,hi,hF⟩ := h
  have h₀ := mul_le_mul_of_nonneg_right (show Birch.cutoff T ≤ threshold T N₀ from le_max_left ..) hu.1
  have h₀' := mul_le_mul_of_nonneg_right
    (show (7680:ℝ)*Riding.Sound.reach k N₀ ≤ threshold T N₀ from le_max_right ..) hu.1
  obtain ⟨ha,hn⟩ := active he hf hs hp hu.1 hD hD' h₁ ((h₀.trans hb).trans_lt hb')
  obtain ⟨ha',hn'⟩ := active he hf hs hp hu.1 hD hD' h₂ ((h₀.trans hc).trans_lt hc')
  exact exclude he hf hs hd hd' h₁ h₂ hl hw hi hu ht hk hF
    (((h₀'.trans hb).trans hb'.le).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ hD) (he.ahead h₁.path _).le))
    (((h₀'.trans hc).trans hc'.le).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ hD) (he.ahead h₂.path _).le))
    ha ha' hn hn'

end Beech

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
