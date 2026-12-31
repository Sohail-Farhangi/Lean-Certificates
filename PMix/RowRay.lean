module

public import PMix.Qualified
public import PMix.TerminalFactor
public import PMix.SliceBounds

/-! # Projecting row directions through the transpose -/
@[expose] public section
noncomputable section
open Matrix PMix.SectionMap
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {M N : Square k} {x y : Row k}

def ray (M : Square k) (x : Row k) := SectionMap.project Mᵀ x

theorem ray_eq (M : Square k) (x : Row k) :
    ray M x = (total (x ᵥ* M))⁻¹ • (x ᵥ* M) := by
  simp only [ray,SectionMap.project,mass,mulVec_transpose,total]

theorem Admissible.ray_mem (h : Admissible δ M) (hx : x ∈ simplex k) :
    ray M x ∈ simplex k :=
  mapsTo_project (fun i j ↦ h.nonneg j i) (fun i ↦ zero_lt_one.trans_le (h.grows i)) hx

theorem Admissible.ray_mul (h : Admissible δ M) (hx : x ∈ simplex k) :
    ray (M * N) x = ray N (ray M x) := by
  have hp : 0 < total (x ᵥ* M) :=
    lt_of_lt_of_le (show 0 < total x from zero_lt_one.trans_eq hx.2.symm) (h.inc hx.1)
  have he : total (ray M x ᵥ* N) = (total (x ᵥ* M))⁻¹ * total (x ᵥ* (M*N)) := by
    simp only [ray_eq,total,smul_vecMul,vecMul_vecMul,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  rw [ray_eq,ray_eq N,he,ray_eq,smul_vecMul,vecMul_vecMul,smul_smul,
    _root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]

theorem Admissible.ray_floor (h : Admissible δ M) (hx : x ∈ simplex k)
    (hs : Spread (x ᵥ* M) δ) (j : Fin k) : δ ≤ ray M x j := by
  have hp : 0 < total (x ᵥ* M) :=
    lt_of_lt_of_le (show 0 < total x from zero_lt_one.trans_eq hx.2.symm) (h.inc hx.1)
  rw [ray_eq,Pi.smul_apply,smul_eq_mul,le_inv_mul_iff₀ hp,mul_comm]
  exact hs j

theorem Admissible.power (h : Admissible δ M) (n : ℕ) : Admissible δ (M^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one _ _
  | succ n ih => rw [pow_succ]; exact ih.mul h

end PMix.Wedge
