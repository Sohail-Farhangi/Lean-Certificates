module

public import PCoeff.MoorPinCover

/-! # Only the part outside all fixed standard windows remains -/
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


def TailEstimate (T : Shining π) :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ 2/a ≤ R ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), massRatio T.row T.L T.R (exiled T a R) u ≤ ε

theorem pin_sum (hk : 4 ≤ k) (hr : Solitary T.row) (ha : 0 < a)
    (hR : 2 ≤ R) (hR' : 2/a ≤ R) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), massRatio T.row T.L T.R (residue T a) u ≤
      massRatio T.row T.L T.R (exiled T a R) u +
      (pairedLaw T.row T.L T.R).real (facingHits T (levy T R) u) / scale k u := by
  have := law_one T.cut T.standard
  have hh : Tendsto (fun u : ℝ ↦ 2*R*wallRate T*u) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hz.const_mul (2*R*wallRate T)
  filter_upwards [unit_small,gently T.toChanneled,hh.eventually (gt_mem_nhds zero_lt_one)]
    with u hu hg hb
  have he := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (pin_cover hk hr ha hR hR' hu.1 hg hb))
  unfold massRatio
  rw [← add_div]
  exact div_le_div_of_nonneg_right (he.trans (measureReal_union_le _ _)) (scale_pos k hu).le

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
