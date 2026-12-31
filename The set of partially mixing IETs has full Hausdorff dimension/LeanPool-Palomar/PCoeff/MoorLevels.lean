module

public import PCoeff.MoorSum

/-! # Summable cost for a cover indexed by height profiles -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

variable {N : ℕ} {L : Tags k N}


def series (k : ℕ) := ∑' n, Cavity.cost k n

theorem series_nn (k : ℕ) : 0 ≤ series k :=
  tsum_nonneg fun n ↦ by unfold Cavity.cost; positivity

theorem small_levels (F : ∀ N, Tags k N → Set (Joint k)) (ha : 0 ≤ a)
    (hb : ∀ N L, Small p E J (F N L) ((1/2:ℝ)^N*a)) :
    Small p E J (⋃ n, ⋃ L, F n L) (series k * a) := by
  have hh (n : ℕ) : Small p E J (⋃ L, F n L) (Cavity.cost k n * a) := by
    have h := small_finite (F n) (by positivity : 0 ≤ (1/2:ℝ)^n*a) (hb n)
    apply h.weaken
    unfold Cavity.cost
    rw [mul_assoc,mul_assoc (256^k : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) (by positivity)
  have hs := small_sum (fun n ↦ ⋃ L, F n L) (fun n ↦ Cavity.cost k n * a)
    (fun n ↦ by unfold Cavity.cost; positivity) ((converges k).mul_right a) hh
  rwa [tsum_mul_right] at hs

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
