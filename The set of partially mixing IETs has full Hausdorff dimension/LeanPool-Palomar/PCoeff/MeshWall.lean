module

public import PCoeff.MeshAvoid

/-! # The two threshold comparisons are strict almost everywhere -/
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


def billLine (i w : Fin k) (z : Fin k → ℝ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun x := basisFee i w x z
  map_add' a b := by simp only [basisFee,Pi.add_apply]; ring
  map_smul' a b := by simp only [basisFee,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def feeLine (p : Rows (Fin k)) (i j w : Fin k) (z : Fin k → ℝ) :
    (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun x := fee p i j w 0 x z
  map_add' _ _ := dotProduct_add ..
  map_smul' _ _ := dotProduct_smul ..

theorem base_cont (i w : Fin k) :
    Continuous (fun a : (Fin k → ℝ) × (Fin k → ℝ) ↦ basisFee i w a.1 a.2) := by
  unfold basisFee
  fun_prop

theorem wall_cont (p : Rows (Fin k)) (i j w : Fin k) :
    Continuous (fun a : (Fin k → ℝ) × (Fin k → ℝ) ↦ fee p i j w 0 a.1 a.2) := by
  have ht : Continuous (fun z ↦ height p (pinch i w 0 z) j) :=
    (continuous_apply j).comp ((row p).continuous_of_finiteDimensional.comp
      (pinch i w 0).continuous_of_finiteDimensional)
  unfold fee dotProduct
  refine continuous_finsetSum _ fun m _ ↦ Continuous.mul ?_ ((continuous_apply m).comp continuous_fst)
  unfold rates
  split_ifs
  · exact continuous_const
  · exact ((continuous_apply j).comp continuous_snd).neg
  · exact ht.comp continuous_snd
  exact (continuous_apply m).comp ((row p).continuous_of_finiteDimensional.comp continuous_snd)

theorem no_ceiling (i w : Fin k) :
    ∀ᵐ a : (Fin k → ℝ) × (Fin k → ℝ) ∂volume, basisFee i w a.1 a.2 ≠ 1 := by
  refine avoid_pair (fun x z ↦ basisFee i w x z ≠ 1)
    (measurableSet_eq_fun (base_cont i w).measurable measurable_const).compl ?_
  filter_upwards [generic_z i] with z hz
  exact avoid (billLine i w z) 1 (by simp [billLine,basisFee,hz]) 1

theorem no_wall (p : Rows (Fin k)) (i j w : Fin k) :
    ∀ᵐ a : (Fin k → ℝ) × (Fin k → ℝ) ∂volume, fee p i j w 0 a.1 a.2 ≠ basisFee i w a.1 a.2 := by
  refine avoid_pair (fun x z ↦ fee p i j w 0 x z ≠ basisFee i w x z)
    (measurableSet_eq_fun (wall_cont p i j w).measurable (base_cont i w).measurable).compl ?_
  filter_upwards [generic_z i] with z hz
  have hh : (feeLine p i j w z - billLine i w z) (Pi.single w 1) ≠ 0 := by
    simp [feeLine,billLine,fee,dotProduct_single,basisFee,rates,hz]
  filter_upwards [avoid _ _ hh 0] with x hx
  exact sub_ne_zero.mp hx

end Strand

end Hinge

end Prism
end PMix.Fixed
