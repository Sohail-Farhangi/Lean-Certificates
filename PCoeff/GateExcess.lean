module

public import PCoeff.GateLoose

/-! # A sufficient bound on the exceptional mass -/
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

def excess (T : Shining π) (a K u : ℝ) :=
  (pairedLaw T.row T.L T.R).real
    (burst T.toChanneled u a \ visitors T.row T.L T.R (K*u)) / scale k u

def SmallExcess (T : Shining π) :=
  ∀ a : ℝ, 0 < a → ∀ K : ℝ, 1 < K →
    ∀ᶠ u in 𝓝[>] (0:ℝ), excess T a K u ≤ K-1

theorem loose_upper (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hf : Solitary T.row)
    (hx : SmallExcess T) {K : ℝ} (hK : 1 < K) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), hitRatio T u ≤
      expected T.row T.L T.R (K*u) * (scale k (K*u) / scale k u) + (K-1) := by
  obtain ⟨a,ha,hh⟩ := product_threshold T.toChanneled (show (0:ℝ) < 1/2 by norm_num)
  have := law_one T.cut T.standard
  have hl := dilate (zero_lt_one.trans hK)
  filter_upwards [unit_small,hl.eventually unit_small,hl.eventually hh,
    hl.eventually (gently T.toChanneled),hx a ha K hK] with u hu hw hb hg he
  have he' := measure_mono_ae (enlarged_hit (le_mul_of_one_le_left hu.1.le hK.le)
    hk ht hf hg hb)
  have h₀ := ENNReal.toReal_mono (measure_ne_top _ _) he'
  have hv := visitors_bound T.cut T.standard T.clean (by omega) hf hw
  refine le_trans (b := ((pairedLaw T.row T.L T.R).real (visitors T.row T.L T.R (K*u)) +
      (pairedLaw T.row T.L T.R).real (burst T.toChanneled u a \
        visitors T.row T.L T.R (K*u))) / scale k u) ?_ ?_
  · apply div_le_div_of_nonneg_right _ (scale_pos k hu).le
    exact le_trans h₀ (measureReal_union_le _ _)
  rw [add_div]
  refine add_le_add ?_ he
  have h₁ := mul_le_mul_of_nonneg_right hv (div_nonneg (scale_pos k hw).le (scale_pos k hu).le)
  rw [← mul_div_assoc,div_mul_cancel₀ _ (scale_pos k hw).ne'] at h₁
  exact h₁

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
