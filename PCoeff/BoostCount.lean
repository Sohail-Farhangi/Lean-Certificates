module

public import PCoeff.BoostBinomial

/-! # Long letters occupy a positive fraction of each sufficiently large window -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Matrix PMix.Window PMix.Tree PMix.Wedge Finset
open scoped Matrix
namespace PMix.Fixed.Boost

variable {k : ℕ} {δ ρ : ℝ} {ι η : Type*} [Fintype ι] [Fintype η]
  {A : ι → Square k} {D : η → Square k} (P : Dictionary ι) (Q : Dictionary η)
  (hp : 0 < ρ) (hl : ρ < 1)

open Real
open scoped Classical

theorem count_rare :
    RareTest (mix P Q hp hl) (fun _ n w ↦ (count w : ℝ) ≤ ρ/4*n) := by
  have h : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  have hb : 1-ρ+ρ*exp (-1) ≤ exp (-(ρ/2)) := by
    linarith only [mul_le_mul_of_nonneg_left h hp.le,add_one_le_exp (-(ρ/2))]
  refine ⟨1,ρ/4,one_pos,by positivity,Eventually.of_forall ?_⟩
  intro n u
  have hh := pow_le_pow_left₀ (show 0 ≤ 1-ρ+ρ*exp (-1) from
    add_nonneg (sub_nonneg.mpr hl.le) (by positivity)) hb n
  rw [← exp_nat_mul,← binomial P Q hp hl n u.length] at hh
  apply le_trans (b := exp (ρ/4*n) *
    ((mix P Q hp hl).iid.ev u.length n (fun w ↦ exp (-(count w : ℝ)))))
  · rw [← Trials.scale]
    apply Trials.mono
    intro w _
    unfold flagOf
    split
    · next hw =>
        rw [← exp_add,one_le_exp_iff]
        linarith only [hw]
    · positivity
  apply (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq
  rw [one_mul,← exp_add]
  congr 1
  ring

end PMix.Fixed.Boost
