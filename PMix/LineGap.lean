module

public import PMix.Stretch

/-! # Pulling a near lattice point backward through an arbitrarily long gap -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge Finset
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {h z u v : Row k} {δ B t η : ℝ} {M : Square k}

def close (η t : ℝ) (h z : Row k) := ‖z - t • h‖ ≤ η

theorem close.project (hp : close η t h z) (ht : 0 < total h) :
    |total z / total h - t| * total h ≤ k * η := by
  calc
    _ = |total (z - t • h)| := by
      rw [show |total z / total h - t| * total h = |(total z / total h - t) * total h| by
        rw [abs_mul,abs_of_pos ht],sub_mul,div_mul_cancel₀ _ ht.ne']
      simp only [total,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,mul_sum]
    _ ≤ _ := bound_sum fun i ↦ (abs_entry _ _).trans hp

theorem close.pull (hp : close η t (h ᵥ* M) (u ᵥ* M)) (hh : Direction δ h)
    (hm : Admissible δ M) (hs : Stretch B M) :
    ‖u - t • h‖ ≤ B * (k * altitude (h ᵥ* M) (u ᵥ* M)) + k * η := by
  let a := total (u ᵥ* M) / total (h ᵥ* M)
  have ht := hh.image hm
  have h₁ : ‖u - a • h‖ ≤ B * (k * altitude (h ᵥ* M) (u ᵥ* M)) := by
    apply (hs.lower _).trans
    rw [sub_vecMul,smul_vecMul]
    exact mul_le_mul_of_nonneg_left (ht.center_bound _) hs.pos.le
  have h₂ : ‖a • h - t • h‖ ≤ k * η := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((norm_total hh.nonneg).trans
      (hm.inc hh.nonneg)) (abs_nonneg _)).trans (hp.project ht.pos)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (a • h) _).trans (add_le_add h₁ h₂)

theorem close.forward (hp : close η t h z) (hq : close η t (h ᵥ* M) v)
    (hs : Stretch B M) : ‖v - z ᵥ* M‖ ≤ (B+1) * η := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (t • (h ᵥ* M)) _).trans
  rw [norm_sub_rev (t • _),← smul_vecMul,← sub_vecMul,add_mul,one_mul,add_comm (B*η)]
  rw [smul_vecMul]
  exact add_le_add hq ((hs.upper _).trans (mul_le_mul_of_nonneg_left hp hs.pos.le))

end PMix.Window
