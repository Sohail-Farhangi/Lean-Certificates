module

public import PCoeff.Roll

/-! # Normalized row products and their two interpretations -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}

open PMix.SectionMap
variable {c d : ℝ}


def direction (l : List (Arrow (Fin k))) := (Speed.length l)⁻¹ • tick l

theorem dual_apply (l : List (Arrow (Fin k))) (x : Fin k → ℝ) :
    dual l *ᵥ x = x ᵥ* product ℝ l := by
  ext i
  simp [dual,mulVec,vecMul,dotProduct,mul_comm]

theorem direction_pos [NeZero k] (l : List (Arrow (Fin k))) (i : Fin k) :
    0 < direction l i := by
  rw [direction,Pi.smul_apply,smul_eq_mul,tick_eq]
  exact mul_pos (inv_pos.mpr (Speed.length_pos _)) (Nat.cast_pos.mpr (itinerary_pos _ _))

theorem direction_mem [NeZero k] (l : List (Arrow (Fin k))) :
    direction l ∈ simplex k := by
  refine ⟨fun i ↦ (direction_pos l i).le,?_⟩
  simp only [direction,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact inv_mul_cancel₀ (Speed.length_pos l).ne'

theorem direction_append [NeZero k] (l v : List (Arrow (Fin k))) :
    direction (l++v) = roll v (direction l) := by
  have ht : dual v *ᵥ tick l = tick (l++v) := by
    rw [dual_apply,tick,tick,product_append,vecMul_vecMul]
  have hp := Speed.length_pos l
  rw [roll,project,mass,show direction l = (Speed.length l)⁻¹ • tick l by rfl,mulVec_smul,ht]
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,smul_smul,
    _root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
  rfl

end Clock

end PMix.Fixed
