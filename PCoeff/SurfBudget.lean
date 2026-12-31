module

public import PCoeff.SurfTerms

/-! # The preassigned small error budget for terminal selection -/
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
namespace Surf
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


structure Budget (T : Shining π) (b c u : ℝ) : Prop where
  pay : Bank.costFactor k*c + k*(2*(wallRate T*u)) < (Speed.length T.L)⁻¹
  cap : k*(2*(wallRate T*u)) < (2*(k:ℝ)+1)*c
  half : wallRate T*u ≤ c/2
  narrow : wallRate T*u < c/b

variable (h : Terms T a K δ L b c A₀ N₀ Q C₁ F₁' R)
include h

theorem Terms.budget : ∀ᶠ a' in usual T, Budget T b c a'.1 := by
  apply Swell.first
  have hp := h.sched.positive
  have hb := zero_lt_one.trans_le h.sched.broad
  have hi : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun u : ℝ ↦ wallRate T*u) (𝓝[>] 0) (𝓝 0) := by
    simpa using hi.const_mul (wallRate T)
  have hl : Tendsto (fun u : ℝ ↦ k*(2*(wallRate T*u))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hh.const_mul 2).const_mul (k:ℝ)
  filter_upwards [hh.eventually (gt_mem_nhds (lt_min (half_pos hp) (div_pos hp hb))),
    hl.eventually (gt_mem_nhds (lt_min (sub_pos.mpr h.cost) (show 0 < (2*(k:ℝ)+1)*c by
      positivity)))] with u hu hv
  have hw := lt_min_iff.mp hu
  have ht := lt_min_iff.mp hv
  exact ⟨by linarith only [ht.1],ht.2,hw.1.le,hw.2⟩

end Surf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
