module

public import PCoeff.ElmLeak

/-! # A uniform exclusion in the bounded pair case -/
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
namespace Elm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}


open Swell
variable {D : ℝ}

theorem leaks (hg : Gauge T a K) (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hQ : 0 < Q) (hQ' : Riding.Fennel.rate b < Q)
    (h₀ : 32 ≤ D) (h₁ : 16*Q ≤ D) (c : ℝ) :
    ∀ᶠ r in usual T, Leak T Q D c r.1 r.2.1 r.2.2 := by
  let L := max (max 1 c) (2*k*c/(Speed.length T.L)⁻¹)
  have hL : 1 ≤ L := (le_max_left ..).trans (le_max_left ..)
  have h₂ : c ≤ L := (le_max_right ..).trans (le_max_left ..)
  have h₃ : 2*k*c ≤ (Speed.length T.L)⁻¹*L :=
    (div_le_iff₀' (fee_pos T.cut)).mp (le_max_right ..)
  have hD : 0 < D := by linarith only [h₀]
  have hi : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₄ : Tendsto (fun u : ℝ ↦ 2*k*(wallRate T*(D*u))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hi.const_mul D).const_mul (wallRate T)).const_mul (2*(k:ℝ))
  have h₅ : Tendsto (fun u : ℝ ↦ wallRate T*u) (𝓝[>] 0) (𝓝 0) := by
    simpa using hi.const_mul (wallRate T)
  filter_upwards [hg.clear hD (zero_lt_one.trans_le hL),Swell.first unit_small T,
    Swell.first (h₄.eventually (gt_mem_nhds (fee_pos T.cut))) T,
    Swell.first (h₅.eventually (gt_mem_nhds T.small)) T]
    with r hc hu h₆ h₇ using leak hg hu.1 hb hQ hQ' h₀ h₁ hL h₂ h₃ h₆.le h₇.le hc

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
