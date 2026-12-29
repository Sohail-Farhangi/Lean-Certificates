module

public import RankOne.Band

/-!
# Characters and rotations of phase on the additive circle

Multiplication by the k-th character is an isometry on complex L².
The function phaseBack cancels the phase of a complex number. Assigning
the value one at zero keeps the factor unimodular everywhere.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

abbrev K := Lp ℂ 2 haar

lemma lp_inner (f g : K) : ⟪f,g⟫_ℂ = pair f g := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply,pair,mul_comm]

lemma lp_mass (f : K) : ‖f‖^2 = mass f := by
  apply Complex.ofReal_injective
  rw [← pair_self,← lp_inner,inner_self_eq_norm_sq_to_K]
  exact Complex.ofReal_pow _ _

lemma lp_pair {f g : K} {F G : Wave} (hf : f =ᵐ[haar] F) (hg : g =ᵐ[haar] G) :
    ⟪f,g⟫_ℂ = pair F G := by
  rw [lp_inner]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x a b
  rw [a,b]

lemma lp_mass_of_ae {f : K} {F : Wave} (h : ∀ᵐ x ∂haar, ‖f x‖ = ‖F x‖) :
    ‖f‖^2 = mass F := by
  rw [lp_mass]
  apply integral_congr_ae
  filter_upwards [h] with x a
  rw [a]

lemma mem_unit_mul {u f : Wave} (hu : Measurable u) (hun : ∀ x, ‖u x‖ = 1)
    (hf : MemLp f 2 haar) : MemLp (u*f) 2 haar := by
  exact hf.norm.mono' (hu.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by simp [hun])

def mult (k : ℤ) (f : K) : K :=
  (mem_unit_mul (char_cont k).measurable (char_norm k) (Lp.memLp f)).toLp _

lemma coe_mult (k : ℤ) (f : K) : mult k f =ᵐ[haar] fun x ↦ char k x * f x :=
  MemLp.coeFn_toLp _

def mode (k : ℤ) : K →ₗᵢ[ℂ] K where
  toFun := mult k
  map_add' f g := by
    apply Lp.ext
    filter_upwards [coe_mult k (f+g),Lp.coeFn_add f g,Lp.coeFn_add (mult k f) (mult k g),
      coe_mult k f, coe_mult k g] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at *
    rw [h1,h2,h3,h4,h5,mul_add]
  map_smul' c f := by
    change mult k (c • f) = c • mult k f
    apply Lp.ext
    filter_upwards [coe_mult k (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (mult k f),
      coe_mult k f] with x h1 h2 h3 h4
    simp only [Pi.smul_apply,smul_eq_mul] at *
    rw [h1,h2,h3,h4,mul_left_comm]
  norm_map' f := by
    change ‖mult k f‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [lp_mass f]
    apply lp_mass_of_ae
    filter_upwards [coe_mult k f] with x hx
    rw [hx,norm_mul,char_norm,one_mul]

lemma coe_mode (k : ℤ) (f : K) : mode k f =ᵐ[haar] fun x ↦ char k x * f x :=
  coe_mult k f

lemma mode_add (k l : ℤ) (f : K) : mode (k+l) f = mode k (mode l f) := by
  apply Lp.ext
  filter_upwards [coe_mode (k+l) f,coe_mode k (mode l f),coe_mode l f] with x a b c
  rw [a,b,c,char_add,Pi.mul_apply,mul_assoc]

lemma mode_fourier (k : ℤ) :
    mode k (@fourierBasis 1 _ 0) = @fourierBasis 1 _ k := by
  apply Lp.ext
  rw [coe_fourierBasis]
  filter_upwards [coe_mode k (@fourierLp 1 _ 2 _ 0),coeFn_fourierLp (T:=1) 2 0,
    coeFn_fourierLp (T:=1) 2 k] with x h1 h2 h3
  rw [h1,h2,h3,fourier_zero,mul_one]
  rfl

/-- Converse phase. Its value at zero avoids any exceptional set. -/
def phaseBack (z : ℂ) : ℂ := if z=0 then 1 else (‖z‖:ℂ)/z

lemma phaseBack_meas : Measurable phaseBack := by
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((Complex.measurable_ofReal.comp measurable_id.norm).div measurable_id)

@[simp] lemma phaseBack_norm (z : ℂ) : ‖phaseBack z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz,phaseBack]
  · simp [phaseBack,hz,Complex.norm_real]

@[simp] lemma phaseBack_mul (z : ℂ) : phaseBack z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0 <;> simp [phaseBack,hz]

end RankOne
