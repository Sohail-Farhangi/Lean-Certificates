module

public import PCoeff.WillowSpend

/-! # The height invariant at a boundary of runs -/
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
namespace Willow
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

def Metered (σ : Side) (D t A₀ : ℝ) (x P v : Space k) (l : List (Arrow (Fin k))) :=
  ∀ m, D < x m → P m ≤ scaleK k A₀ (stage σ D t x v l)*t + pool t v

theorem initial (ha : 0 ≤ A₀) (ht : 1 ≤ t) (hv : ∀ m, 0 < v m)
    {P : Space k} (hp : P ≤ v) (hs : ∀ m, v m ≤ 1) :
    Metered σ D t A₀ x P v l := by
  have ht' := zero_le_one.trans ht
  intro m _
  exact (hp m).trans ((hs m).trans (ht.trans
    ((le_mul_of_one_le_left ht' (scale_one k ha _)).trans
      (le_add_of_nonneg_right (pool_pos ht' hv)))))

theorem finish {P : Space k} (h : Metered σ D t A₀ x P v l)
    (ha : 0 ≤ A₀) (ht : 0 ≤ t) (hm : D < x m) (hv : v m ≤ P m+t) :
    v m ≤ capK k A₀*t := by
  have h₁ : scaleK k A₀ (stage σ D t x v l) ≤ scaleK k A₀ 0 :=
    pow_le_pow_right₀ (base_one k ha) (Nat.sub_le_sub_left (Nat.zero_le _) _)
  unfold capK
  linarith only [hv,h m hm,mul_le_mul_of_nonneg_right h₁ ht,pool_cap t v]

end Willow

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
