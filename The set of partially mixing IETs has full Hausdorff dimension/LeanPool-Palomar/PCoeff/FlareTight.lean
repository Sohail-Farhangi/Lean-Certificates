module

public import PCoeff.FlarePaid

/-! # Logarithmic factors are absorbed by the return error -/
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


theorem sizes (n : ℕ) :
    Tendsto (fun u ↦ Hinge.size u ^ n * u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Axis.Rate (fun u ↦ u) (-1) := by
    refine ⟨fun _ hu ↦ hu,?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [unit_small] with u hu
    have hh := steps_pos hu
    have he : Real.log u = -Hinge.size u := by
      rw [Hinge.size,one_div,Real.log_inv,neg_neg]
    rw [he,neg_div,div_self hh.ne']
  exact log_power h (by norm_num) n

theorem tight (T : Shining π) (C₁ : ℝ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      k*(2*(wallRate T*(C₁*u))*(sizeCost k (Hinge.size u)*amp T)) < T.eps := by
  have hh := (sizes (15*k)).const_mul ((k:ℝ)*2*wallRate T*C₁*32*amp T)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds T.small)] with u hu
  rw [cost]
  linarith only [hu]

end Flare

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
