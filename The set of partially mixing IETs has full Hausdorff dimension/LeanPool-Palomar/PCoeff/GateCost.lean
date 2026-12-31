module

public import PCoeff.GateTree

/-! # Exponential cost of one bad-site pattern -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable (F : ℕ → Square k) (J : Finset ℕ) {R : ℝ}


def fan (k : ℕ) (B : ℝ) := (2*(1+B)+1)^k

theorem fan_ge (k : ℕ) (hb : 0 < B) : 1 ≤ fan k B :=
  one_le_pow₀ (by linarith)

def branches (B c : ℝ) (m n : ℕ) (J : Finset ℕ) :=
  paths F (charged J {n-1}) B (2*exp (c*m)) n

theorem cost (hb : 0 < B) (hc : 0 < c) (hm : J ∈ patterns c m) (n : ℕ) :
    ((branches F B c m n J).card:ℝ) ≤
      5^k * fan k B * exp (((k:ℝ)+2*log (fan k B))*c*m) := by
  have hu := fan_ge k hb
  have h₁ : (2*(2*exp (c*m))+1)^k ≤ 5^k * exp (k*(c*m)) := by
    rw [exp_nat_mul,← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [one_le_exp_iff.mpr (show 0 ≤ c*m by positivity)]) _
  have h₂ : (fan k B)^paid (charged J {n-1}) n ≤ fan k B * exp (2*log (fan k B)*c*m) := by
    have hp : (paid (charged J {n-1}) n:ℝ) ≤ 2*c*m+1 := by
      have h : paid (charged J {n-1}) n ≤ 2*J.card + 1 := by
        apply (Finset.card_le_card Finset.inter_subset_left).trans
        simpa using charged_card J {n-1}
      have hh : (paid (charged J {n-1}) n:ℝ) ≤ 2*J.card + 1 := by exact_mod_cast h
      linarith only [hh,(mem_filter.mp hm).2]
    have hh := exp_log (zero_lt_one.trans_le hu)
    conv_lhs => rw [← hh,← exp_nat_mul]
    conv_rhs => lhs; rw [← hh]
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hp (log_nonneg hu)]
  apply (paths_bound F _ hb (by positivity) n).trans
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← exp_add]
  congr 2
  ring

end PMix.Window.Gate
