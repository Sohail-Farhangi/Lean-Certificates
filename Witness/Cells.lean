module
public import Witness.Signs
/-! The residue classes at one level form a partition. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset

def fibre (h : ℕ) {d : ℕ} (i : Cell d) := univ.filter (fun j : Cell h => cell d j.val = i)
theorem sum_partition {h d : ℕ} (f : Cell h → ℝ) :
    ∑ i : Cell d, ∑ j ∈ fibre h i, f j = ∑ j, f j :=
  sum_fiberwise univ (fun j : Cell h => cell d j.val) f

theorem width_add (d k : ℕ) : width (d+k) = width d * width k := pow_add _ _ _

theorem fibre_size {h d : ℕ} (i : Cell d) (hd : d ≤ h) :
    (fibre h i).card ≤ width (h-d) := by
  rw [← card_range (width (h-d))]
  refine card_le_card_of_injOn (fun j : Cell h => j.val / width d) ?_ ?_
  · intro j _
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (width_pos _),← width_add,Nat.sub_add_cancel hd]
    exact j.isLt
  · intro x hx y hy e
    have eq := congrArg Fin.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    change x.val % width d = y.val % width d at eq
    change x.val / width d = y.val / width d at e
    apply Fin.ext
    rw [← Nat.mod_add_div x.val (width d),eq,e,Nat.mod_add_div]

def root (h : ℕ) : ℝ := 8^h
theorem root_pos (h : ℕ) : 0 < root h := by unfold root; positivity
theorem root_sq (h : ℕ) : root h ^ 2 = width h := by
  unfold root width
  rw [← pow_mul,mul_comm, pow_mul]
  push_cast
  norm_num

theorem root_large {a : ℝ} : ∀ᶠ h : ℕ in Filter.atTop, a < root h :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 8 by norm_num)).eventually
    (Filter.eventually_gt_atTop a)

theorem level_ratio (d : ℕ) :
    (width d : ℝ) * (price d)^4 * (1/4 : ℝ)^d = 1 := by
  unfold width price
  rw [← pow_mul,mul_comm d,pow_mul]
  push_cast
  rw [← mul_pow, ← mul_pow]
  norm_num

end Witness
