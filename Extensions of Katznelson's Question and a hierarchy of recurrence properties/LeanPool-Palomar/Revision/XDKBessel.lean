module
public import Revision.XDKMean

/-! The Bessel estimate for a family orthogonal in the interval mean. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem bessel {v : H} (hv : ‖v‖ ≤ 1) {w : ℕ → ℤ → H} (hw : ∀ i n, ‖w i n‖ ≤ 1)
    (M : Mean ℤ) (h : ∀ i j, i ≠ j → M.E (fun n => ⟪w i n,w j n⟫) = 0)
    (z : ℝ) (hz : ∀ i, M.E (fun n => ⟪v,w i n⟫) = z) : z = 0 := by
  have ip (x y : H) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      |⟪x,y⟫| ≤ 1 := (abs_real_inner_le_norm x y).trans ((mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hp (i j : ℕ) : Bnd (fun n => ⟪w i n,w j n⟫) :=
    ⟨1,fun _ => ip _ _ (hw _ _) (hw _ _)⟩
  have hv' (i : ℕ) : Bnd (fun n => ⟪v,w i n⟫) :=
    ⟨1,fun _ => ip _ _ hv (hw _ _)⟩
  by_contra hn
  have hpz := sq_pos_of_ne_zero hn
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / z^2)
  let I := Finset.range N
  have row (i : ℕ) := M.total I (hp i)
  have gr := M.total I fun i => (row i).1
  have vr := M.total I hv'
  have bound : M.E (fun n => ∑ i ∈ I, ∑ j ∈ I, ⟪w i n,w j n⟫) ≤ N := by
    rw [gr.2]
    refine le_trans (b:=∑ _ ∈ I, (1:ℝ)) (sum_le_sum fun i hi => ?_) (by simp [I])
    rw [(row i).2, sum_eq_single_of_mem i hi (fun j _ hj => h i j hj.symm)]
    exact (le_abs_self _).trans (M.bound fun n => ip _ _ (hw i n) (hw i n))
  have hh := M.mono (vr.1.scale (2*z)) ((Bnd.const 1).add (gr.1.scale (z^2)))
    (fun n => by
      let W := ∑ i ∈ I, w i n
      have he : 2*z*⟪v,W⟫ ≤ 1 + z^2*⟪W,W⟫ := by
        have ht := norm_sub_sq_real v (z • W)
        rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at ht
        rw [real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg ‖v-z • W‖, norm_nonneg v]
      rw [Finset.sum_comm (s:=I) (t:=I) (f:=fun i j => ⟪w i n,w j n⟫)]
      simpa only [W,inner_sum,sum_inner] using he)
  rw [M.scale vr.1, M.add (Bnd.const 1) (gr.1.scale (z^2)), M.const, M.scale gr.1,
      vr.2] at hh
  simp only [hz, sum_const, nsmul_eq_mul, I, card_range] at hh
  nlinarith [(div_lt_iff₀ hpz).mp hN, mul_le_mul_of_nonneg_left bound hpz.le]

end Katznelson.Steps.Bands
end
