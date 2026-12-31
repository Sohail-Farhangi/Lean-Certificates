module

public import PCoeff.MoorBound

/-! # Summing the normalized costs of a countable cover -/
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


variable {ι : Type}

theorem small_sum [Countable ι] (F : ι → Set (Joint k)) (c : ι → ℝ) (hn : ∀ n, 0 ≤ c n)
    (hs : Summable c) (h : ∀ n, Small p E J (F n) (c n)) :
    Small p E J (⋃ n, F n) (∑' n, c n) := by
  unfold Small at *
  refine (mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le).trans ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hn hs,← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum h

theorem small_finite [Fintype ι] (F : ι → Set (Joint k)) (hn : 0 ≤ a)
    (h : ∀ n, Small p E J (F n) a) :
    Small p E J (⋃ n, F n) (Fintype.card ι * a) := by
  simpa only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    small_sum F (fun _ ↦ a) (fun _ ↦ hn) ((hasSum_fintype _).summable) h

theorem Small.subset (h : Small p E J G a) (F : Set (Joint k)) (he : F ⊆ G) :
    Small p E J F a :=
  (mul_le_mul_of_nonneg_left (measure_mono he) bot_le).trans h

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
