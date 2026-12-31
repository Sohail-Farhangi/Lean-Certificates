module

public import PMix.LoopForm
public import PMix.SecondLower

/-! # The inverse alternating form on height directions -/
@[expose] public section
noncomputable section
open Matrix
open scoped Matrix
namespace PMix.Reversal
open PMix.Rauzy PMix.Wedge

variable {n k : ℕ}

def dualForm (k : ℕ) : Square k := (form ℝ k)⁻¹

theorem dual_unit (hk : Even k) : IsUnit (dualForm k) :=
  ⟨⟨_,form ℝ k,Matrix.nonsing_inv_mul _ (form_det_isUnit ℝ hk),
    Matrix.mul_nonsing_inv _ (form_det_isUnit ℝ hk)⟩,rfl⟩

theorem dual_skew (hk : Even k) : (dualForm k)ᵀ = -dualForm k := by
  have ht := congrArg Matrix.transpose
    (Matrix.mul_nonsing_inv _ (form_det_isUnit ℝ hk))
  rw [transpose_mul,transpose_form,Matrix.mul_neg,transpose_one] at ht
  apply (form_isUnit ℝ hk).mul_left_inj.mp
  rw [neg_mul,dualForm,Matrix.nonsing_inv_mul _ (form_det_isUnit ℝ hk)]
  rw [← ht,neg_neg]

theorem dual_preserved {l : List (Arrow (Fin (n+1)))}
    (hk : Even (n+1)) (h : Walk (reversal n) l (reversal n)) :
    Preserves (dualForm (n+1)) (product ℝ l) := by
  have hs := loop_symplectic h
  let M := product ℝ l
  let Ω := form ℝ (n+1)
  change Mᵀ * Ω * M = Ω at hs
  apply (form_isUnit ℝ hk).mul_left_inj.mp
  apply (h.product_isUnit ℝ).mul_left_inj.mp
  change M * Ω⁻¹ * Mᵀ * Ω * M = Ω⁻¹ * Ω * M
  rw [Matrix.mul_assoc (M * Ω⁻¹),Matrix.mul_assoc (M * Ω⁻¹),hs,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul Ω (form_det_isUnit ℝ hk),Matrix.one_mul,Matrix.mul_one]

theorem dual_transverse (hn : 4 ≤ k) (hk : Even k) : Transverse (dualForm k) := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  let c : Fin k := ⟨2,by omega⟩
  have hab : a < b := (show (0:ℕ) < 1 by decide)
  have hbc : b < c := (show (1:ℕ) < 2 by decide)
  let x : Row k := Pi.single a 1 - Pi.single b 1
  refine ⟨x ᵥ* form ℝ k,?_,?_⟩
  · intro h
    have he := congrFun (congrFun h a) c
    simp only [x,sub_vecMul,single_vecMul,one_smul,cross,Pi.one_apply,Pi.sub_apply,
      row_apply,form_above ℝ (hab.trans hbc),form_above ℝ hbc,form_diag,form_below ℝ hab,
      Pi.zero_apply] at he
    norm_num at he
  · rw [pair,dualForm,vecMul_vecMul,Matrix.mul_nonsing_inv _ (form_det_isUnit ℝ hk),
      vecMul_one]
    simp [x,sub_dotProduct]

end PMix.Reversal
