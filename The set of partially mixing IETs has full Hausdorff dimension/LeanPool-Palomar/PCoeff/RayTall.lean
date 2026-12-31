module

public import PCoeff.RayWeight

/-! # The total contribution of the exceptionally tall blocks -/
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
open Mosaic Thread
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

namespace Anchor
variable (h : Anchor p)

open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))} {D : Port p E J h.chart.val}

variable {ρ T : ℝ}
open Real


theorem big_sum (K : Return.Cut p E J) (hs : Standard p) (hρ : 0 < ρ)
    (hM : Exponential p E J ρ) (hT : 1 ≤ T) (B : Finset (Block p E J 1))
    (hB : ∀ b ∈ B, T < roof 1 b) :
    ∑ b ∈ B, (roof 1 b + 1) * (pairedLaw p E J).real (Dock.piece p E J Set.univ b) ≤
      2 * exp (-(ρ*T)) * expMass p E J ρ := by
  have := law_one K hs
  let μ := pairedLaw p E J
  have hm : (∑ b ∈ B, exp (ρ * roof 1 b) * (roof 1 b * ticket b)) ≤ expMass p E J ρ :=
    (show Summable _ from hM).sum_le_tsum B fun b _ ↦
      mul_nonneg (exp_pos _).le (mul_nonneg (roof_nn K b) measureReal_nonneg)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  have hh := hB b hb
  have ht : μ.real (Dock.piece p E J Set.univ b) ≤ ticket b :=
    measureReal_mono inter_subset_right
  have he : 1 ≤ exp (-(ρ*T)) * exp (ρ*roof 1 b) := by
    rw [← exp_add,one_le_exp_iff]
    nlinarith
  have hn : 0 ≤ roof 1 b * ticket b := mul_nonneg (roof_nn K b) measureReal_nonneg
  have hd := le_mul_of_one_le_left hn he
  change (roof 1 b + 1) * μ.real (Dock.piece p E J Set.univ b) ≤ _
  have hp : 0 ≤ μ.real (Dock.piece p E J Set.univ b) := measureReal_nonneg
  linarith only [hd,mul_le_mul_of_nonneg_right (show roof 1 b+1 ≤ 2*roof 1 b by linarith)
    hp,
    mul_le_mul_of_nonneg_left ht (roof_nn K b)]

end Anchor

end Strand

end Hinge

end Prism
end PMix.Fixed
