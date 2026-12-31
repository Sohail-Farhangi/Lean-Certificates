module

public import PCoeff.FogStrut

/-! # Uniform suspension volume for a finite chart -/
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


def mist (p : Rows (Fin k)) (T d : ℝ) : Set (Fin k → ℝ) :=
  ⋃ a : Fin k × Fin k, strut p a.1 a.2 T d

theorem mist_meas (p : Rows (Fin k)) (T d : ℝ) : MeasurableSet (mist p T d) := by
  have hm (A : List (Fin k)) (i : Fin k) :
      MeasurableSet {z | RowControl A z T d i} := by
    have hc (j : Fin k) : Continuous (fun z ↦ |position A z j|) :=
      (readFlag A j).continuous_of_finiteDimensional.abs
    simp only [RowControl,ofPred_and,ofPred_forall]
    exact (measurableSet_le (hc _).measurable measurable_const).inter (MeasurableSet.iInter
      fun _ ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le (hc _).measurable measurable_const)
  exact MeasurableSet.iUnion fun _ ↦ (hm _ _).inter (hm _ _)

theorem mist_bound (hk : 3 ≤ k) (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hz : ∀ m, 0 < height p z m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d T : ℝ, 0 < d → d ≤ T →
      volume (mist p T d) ≤ ENNReal.ofReal (K*T*d^(k-1)) := by
  choose K hn hK using fun a : Fin k × Fin k ↦ strut_bound hk hp ho hz a.1 a.2
  refine ⟨∑ a, K a,Finset.sum_nonneg (fun _ _ ↦ hn _),?_⟩
  intro d T hd hT
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype,Finset.sum_mul,Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mul_nonneg
      (mul_nonneg (hn a) (hd.le.trans hT)) (pow_nonneg hd.le _))]
  exact Finset.sum_le_sum fun a _ ↦ hK a d T hd hT

end Strand

end Hinge

end Prism
end PMix.Fixed
