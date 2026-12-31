module

public import PMix.RepeatedDetour
public import PMix.Blade

/-! # A loop whose two independent directions grow linearly -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace PMix.Reversal
open PMix.Rauzy PMix.Wedge

variable {n : ℕ} {b c : Fin (n+1)}

def slope (c : Fin (n+1)) : Square (n+1) :=
  generator ℝ c * topLoop ℝ n + topLoop ℝ n * generator ℝ 0

theorem zero_quadratic (hc : 0 < c) (hz : c < Fin.last n) :
    generator ℝ c * topLoop ℝ n * generator ℝ 0 = 0 := by
  have h0 := hc.trans hz
  simp only [generator_blocks,topLoop,topStart_eq,Matrix.mul_add,Matrix.mul_one,
    Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,block_mul,mem_Ioi,mem_Iio,
    ite_eq_left hz,ite_eq_right hz.not_gt,ite_eq_left h0,ite_eq_left hc,
    ite_eq_right hc.not_gt,Matrix.zero_mul]
  abel

theorem slope_rank (hb : 0 < b) (hc : b < c) (hz : c < Fin.last n) :
    cross ((slope c).col b) ((slope c).col (Fin.last n)) ≠ 0 := by
  intro he
  have h := congrFun (congrFun he 0) c
  have h0 := hb.trans hc
  have h1 := hc.trans hz
  have h2 := hb.trans h1
  simp only [slope,generator_blocks,topLoop,topStart_eq,Matrix.mul_add,Matrix.mul_one,
    Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.one_mul,block_mul,mem_Ioi,mem_Iio,ite_eq_left hz,
    ite_eq_right hz.not_gt,ite_eq_left h2] at h
  simp only [cross,Matrix.col_apply,Matrix.add_apply,Matrix.sub_apply,block,Matrix.of_apply,
    mem_Iio,mem_Ioi,hb,hc,hz,h1,h2,hc.not_gt,hz.ne',h0.ne',h2.ne',h0.ne,hz.not_gt] at h
  norm_num at h

theorem affine_loop (hc : 0 < c) (hz : c < Fin.last n) (m : ℕ) :
    ∃ E, Walk (reversal n) E (reversal n) ∧
      product ℝ E = topLoop ℝ n + (m:ℝ) • slope c := by
  have hn : 0 < n := hc.trans hz
  refine ⟨_,(walk_weave hz m).append ((walk_bottom hn).copies m),?_⟩
  rw [product_append,product_weave ℝ hz,product_copies,bottom_matrix,shear_pow,mul_one]
  simp only [shear,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,zero_quadratic hc hz,smul_zero,add_zero,slope,smul_add]
  abel

end PMix.Reversal
