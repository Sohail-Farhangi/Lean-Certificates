module

public import PCoeff.SparkEncounter

/-! # Half-gap precision with two independent fixed dilations -/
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


def Fine (T : Shining π) (X z : Space k) (u v : ℝ) :=
  ∀ {H : Block T.row T.L T.R 1} {x g}, widthMap H x = X →
    Entrance T X z → Encounter T H x z g v →
    Precision T X z u (g/2) (tariff' T*u*g)

theorem fine (h : Gauge T a K) (hc : 0 < C₁) (hd : 0 < D) :
    ∀ᶠ r in usual T, Fine T r.2.1 r.2.2 (C₁*r.1) (D*r.1) := by
  obtain ⟨ρ,hρ,hM⟩ := exp_moment T.cut T.standard
  have hk := h.size
  have h₁ : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨δ,hδ,h₂,_,h₃⟩ := cutoff T.cut (inv_pos.mpr h₁)
  have hs : Small T (strays T.row T.L T.R δ (Site.factor k ρ)) :=
    strays_limit T.cut T.standard T.clean (by omega) h.solitary hρ hM hδ h₃
  have hK : 0 < 1+2*cloudCost k 0 := by unfold cloudCost; simp only [zero_mul]; positivity
  have hh : Small T (fun u ↦ Cavity.cloud T.row T.L T.R ((1+2*cloudCost k 0)*u)) :=
    Cavity.vanished T.cut T.standard T.clean hK
  have hv := (size_top.comp (dilate hd)).eventually (eventually_ge_atTop (2*tariff' T*C₁/D))
  filter_upwards [Swell.first hv T,Swell.first unit_small T,exclude hs hd,exclude hh hd]
  rintro ⟨u,X,z⟩ ht hu hs₀ h₀ H x g rfl he hf
  have hk' : k*δ ≤ 1 := by
    calc
      _ ≤ k*(k:ℝ)⁻¹ := mul_le_mul_of_nonneg_left h₂ h₁.le
      _ = 1 := mul_inv_cancel₀ h₁.ne'
  refine encounter_bound hk h.solitary he (mul_nonneg hc.le hu.1.le) hf hs₀ h₀ hδ hk' ?_
  change 2*tariff' T*C₁/D ≤ Hinge.size (D*u) at ht
  unfold speedAt
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp ht) hu.1.le]

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
