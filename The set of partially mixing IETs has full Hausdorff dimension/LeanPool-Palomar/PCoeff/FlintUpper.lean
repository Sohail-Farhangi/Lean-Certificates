module

public import PCoeff.FlintCover

/-! # Global upper bound using only pinned comparisons -/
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

theorem residue_upper (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hf : Solitary T.row) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      hitRatio T u ≤ expected T.row T.L T.R u +
        massRatio T.row T.L T.R (residue T a) u := by
  obtain ⟨a,ha,hh⟩ := product_threshold T.toChanneled (show (0:ℝ) < 1/2 by norm_num)
  let b := min a (1/2)
  have hb₀ : 0 < b := lt_min ha (by norm_num)
  refine ⟨b,hb₀,?_⟩
  have := law_one T.cut T.standard
  filter_upwards [unit_small,hh,gently T.toChanneled,readied T.toChanneled b] with u hu hb hg hr
  have he := measure_mono_ae (hit_residue hk ht hf hg hr
    (fun s t h ↦ hb s t (h.trans_le (min_le_left _ _))) ⟨hb₀,min_le_right _ _⟩)
  have he' := ENNReal.toReal_mono (measure_ne_top _ _) he
  have hv := visitors_bound T.cut T.standard T.clean (by omega) hf hu
  refine le_trans (b := ((pairedLaw T.row T.L T.R).real (visitors T.row T.L T.R u) +
      (pairedLaw T.row T.L T.R).real (residue T b u)) / scale k u) ?_ ?_
  · apply div_le_div_of_nonneg_right _ (scale_pos k hu).le
    exact le_trans he' (measureReal_union_le _ _)
  rw [add_div]
  exact add_le_add hv le_rfl


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
