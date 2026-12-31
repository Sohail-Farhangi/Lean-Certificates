module

public import PCoeff.Flags
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The linear height map and its normalizing functional -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


theorem position_add (a : List (Fin k)) (x y : Fin k → ℝ) (i : Fin k) :
    position a (x+y) i = position a x i + position a y i := by
  induction a with
  | nil => simp [position]
  | cons j a ih =>
    by_cases h : i = j
    · simp [position,h]
    simp only [position,h,↓reduceIte,Pi.add_apply,ih]
    ring

def readFlag (a : List (Fin k)) (i : Fin k) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun x := position a x i
  map_add' x y := position_add a x y i
  map_smul' t x := position_smul a t x i

def row (p : Rows (Fin k)) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun := height p
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,height_eq,up,dn,position_add]
    ring
  map_smul' t x := by
    funext i
    simp only [Pi.smul_apply,height_eq,up,dn,position_smul,RingHom.id_apply,smul_eq_mul]
    ring

def total (p : Rows (Fin k)) : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
  (∑ i, LinearMap.proj i).comp (row p)

theorem total_eq (p : Rows (Fin k)) (x : Fin k → ℝ) : total p x = ∑ i, height p x i := by
  simp [total,row]

theorem cone_closed (p : Rows (Fin k)) : IsClosed (cone p) := by
  have he : cone p = (⋂ i, {x | 0 ≤ readFlag p.top i x}) ∩
      (⋂ i, {x | readFlag p.bottom i x ≤ 0}) := by
    ext x
    simp only [cone,mem_ofPred_eq,mem_inter_iff,mem_iInter,dn,up,neg_nonneg]
    rfl
  rw [he]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const
    (readFlag p.top i).continuous_of_finiteDimensional).inter
    (isClosed_iInter fun i ↦ isClosed_le (readFlag p.bottom i).continuous_of_finiteDimensional
      continuous_const)

end Suspend

end PMix.Fixed
