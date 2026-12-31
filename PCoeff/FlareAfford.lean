module

public import PCoeff.FlareTight

/-! # All fixed enlargements eventually fit within the separation budget -/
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
namespace Flare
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


def power (k : ℕ) := 15*k+2

theorem afford (T : Shining π) (hC : 0 < C₁) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 1 ≤ Hinge.size u ∧ k ≤ Hinge.size u ∧
      ∀ g b : ℝ, 0 < b → Hinge.size u ^ power k * g ≤ k*b → Affordable T u (C₁*u) g b := by
  let c := 32 * amp T * tariff' T * C₁
  have ha := zero_lt_one.trans_le (ample' T)
  have ht := price' T
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [tight T C₁,unit_small,size_top.eventually (eventually_ge_atTop 1),
    size_top.eventually (eventually_ge_atTop (k:ℝ)),
    size_top.eventually (eventually_ge_atTop (c*k))] with u hu hp hL hk he
  refine ⟨hL,hk,fun g b hb hg ↦ ⟨hu,?_⟩⟩
  let L := Hinge.size u
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hx : c*(Hinge.size u ^ power k *g) ≤ Hinge.size u*b := (mul_le_mul_of_nonneg_left hg hc.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he hb.le)
  rw [cost,Glow.width,div_mul_eq_mul_div]
  apply (le_div_iff₀ hL').mpr
  apply le_of_mul_le_mul_left _ hL'
  have hh := mul_le_mul_of_nonneg_left hx hp.1.le
  unfold power c at hh
  rw [pow_add] at hh
  unfold L
  linarith only [hh]

end Flare

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
