module

public import PCoeff.HarborShort
public import PCoeff.CutRim

/-! # Volume of finite sweeps in an invariant base -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

open Prism.Hinge.Strand
variable {A G B : Set ℝ}


def sweep (T : ℝ → ℝ) (A B : Set ℝ) (n : ℕ) :=
  ⋃ j ∈ Finset.range n, (T^[j] ⁻¹' B) ∩ A

theorem pull (ht : MeasurePreserving T (volume.restrict A) (volume.restrict A))
    (hb : MeasurableSet B) (ha : B ⊆ A) (j : ℕ) :
    volume.real (T^[j] ⁻¹' B ∩ A) = volume.real B := by
  have hy := (ht.iterate j).measureReal_preimage hb.nullMeasurableSet
  simpa only [Measure.real,Measure.restrict_apply hb,
    Measure.restrict_apply (hb.preimage (ht.iterate j).measurable),inter_eq_left.mpr ha]
    using hy

theorem sweep_sub (T : ℝ → ℝ) (A B : Set ℝ) (n : ℕ) : sweep T A B n ⊆ A :=
  iUnion₂_subset (fun _ _ ↦ inter_subset_right)

theorem sweep_le (ht : MeasurePreserving T (volume.restrict A) (volume.restrict A))
    (hb : MeasurableSet B) (ha : B ⊆ A) (n : ℕ) :
    volume.real (sweep T A B n) ≤ n * volume.real B := by
  refine (measureReal_biUnion_finset_le _ (fun j ↦ (T^[j] ⁻¹' B) ∩ A)).trans ?_
  simp only [pull ht hb ha,Finset.sum_const,Finset.card_range,nsmul_eq_mul,le_refl]

end Harbor
end RankBand
end PMix.Fixed
