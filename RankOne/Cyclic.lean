module

public import RankOne.Haar
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Measurable multiples in a closed cyclic space

For a vector w, use the finite measure with density |w|². Multiplication
by w transfers L² approximation for this measure to ordinary Haar L²
approximation. Trigonometric polynomials are dense for the weighted
measure by continuous approximation on the compact circle.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

open scoped ENNReal

lemma lp_square {ν : Measure T} (f : Lp ℂ 2 ν) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂ν := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  have h : ⟪f,f⟫_ℂ = (‖f‖:ℂ)^2 := inner_self_eq_norm_sq_to_K f
  rw [← h,L2.inner_def]
  simp only [RCLike.inner_apply,Complex.mul_conj',Complex.ofReal_pow]

def density (w : K) (x : T) : ℝ≥0∞ := ENNReal.ofReal (‖w x‖^2)

abbrev weightedHaar (w : K) : Measure T := haar.withDensity (density w)

instance (w : K) : IsFiniteMeasure (weightedHaar w) :=
  isFiniteMeasure_withDensity_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp w).aestronglyMeasurable).mp (Lp.memLp w)).2

lemma density_meas (w : K) : Measurable (density w) :=
  ((Lp.stronglyMeasurable w).measurable.norm.pow_const 2).ennreal_ofReal

lemma density_fin (w : K) : ∀ᵐ x ∂haar, density w x < ∞ :=
  Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

lemma transfer_mem {g w : K} {u : Wave} (hu : Measurable u)
    (he : g =ᵐ[haar] (fun x ↦ u x*w x)) : MemLp u 2 (weightedHaar w) := by
  rw [memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable,weightedHaar,
    integrable_withDensity_iff_integrable_smul' (density_meas w) (density_fin w)]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  apply hi.congr
  filter_upwards [he] with x hx
  simp only [hx,density, ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,norm_mul,mul_pow,mul_comm]

lemma transfer_norm {g w : K} {u : Wave} {a : Lp ℂ 2 (weightedHaar w)}
    (he : g =ᵐ[haar] (fun x ↦ u x*w x)) (ha : a =ᵐ[weightedHaar w] u) :
    ‖g‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [lp_square,lp_square]
  have h : (∫ x, ‖a x‖^2 ∂weightedHaar w) = ∫ x, ‖u x‖^2 ∂weightedHaar w := by
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hx]
  rw [h,weightedHaar,integral_withDensity_eq_integral_toReal_smul (density_meas w) (density_fin w)]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [hx,density, ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,norm_mul,mul_pow,mul_comm]

abbrev fourierSpan : Submodule ℂ C(T, ℂ) := Submodule.span ℂ (Set.range (@fourier 1))

theorem dense_polys (ν : Measure T) [IsFiniteMeasure ν] :
    Dense (ContinuousMap.toLp 2 ν ℂ '' (fourierSpan : Set C(T,ℂ))) := by
  have hd : Dense (fourierSpan : Set C(T,ℂ)) := by
    intro f
    rw [← Submodule.topologicalClosure_coe]
    unfold fourierSpan
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  exact (ContinuousMap.toLp_denseRange ℂ ν ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).dense_image
    (ContinuousMap.toLp 2 ν ℂ).continuous hd

lemma orbit_poly (A : Submodule ℂ K) {w : K} (hm : ∀ k, mode k w ∈ A)
    {p : C(T,ℂ)} (hp : p ∈ fourierSpan) :
    ∃ v ∈ A, (v : K) =ᵐ[haar] (fun x ↦ p x*w x) := by
  induction hp using Submodule.span_induction with
  | mem y h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨_,hm i,coe_mode i w⟩
  | zero =>
    refine ⟨0,A.zero_mem,?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 haar] with x hx
    rw [hx,Pi.zero_apply,ContinuousMap.zero_apply,zero_mul]
  | add p q _ _ ih ij =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ij
    refine ⟨a+b,A.add_mem ha hb,?_⟩
    filter_upwards [Lp.coeFn_add a b,ea,eb] with x h e1 e2
    rw [h,Pi.add_apply,ContinuousMap.add_apply,e1,e2,add_mul]
  | smul c p _ ih =>
    obtain ⟨a,ha,ea⟩ := ih
    refine ⟨c • a,A.smul_mem c ha,?_⟩
    filter_upwards [Lp.coeFn_smul c a,ea] with x h e
    rw [h,Pi.smul_apply,ContinuousMap.smul_apply,e,smul_eq_mul,smul_eq_mul,mul_assoc]

/-- Every square-integrable measurable multiple of w lies in its
closed cyclic space. The auxiliary measure absorbs the weight exactly. -/
theorem cyclic_multiple (A : Submodule ℂ K) (hc : IsClosed (A : Set K))
    {w : K} (hm : ∀ k, mode k w ∈ A) {g : K} {u : Wave} (hu : Measurable u)
    (he : g =ᵐ[haar] (fun x ↦ u x*w x)) : g ∈ A := by
  rw [← SetLike.mem_coe, ← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let h := transfer_mem hu he
  let a := h.toLp u
  obtain ⟨b,⟨p,hp,rfl⟩,hb⟩ := Metric.mem_closure_iff.mp (dense_polys (weightedHaar w) a) ε hε
  obtain ⟨v,hv,ev⟩ := orbit_poly A hm hp
  refine ⟨v,hv,?_⟩
  rw [dist_eq_norm] at hb ⊢
  apply lt_of_eq_of_lt _ hb
  apply transfer_norm (w:=w) (u:=fun x ↦ u x-p x)
  · filter_upwards [Lp.coeFn_sub g v,he,ev] with x h1 h2 h3
    rw [h1,Pi.sub_apply,h2,h3,sub_mul]
  · filter_upwards [Lp.coeFn_sub a (ContinuousMap.toLp 2 (weightedHaar w) ℂ p),
      h.coeFn_toLp,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (weightedHaar w) p] with x h1 h2 h3
    rw [h1,Pi.sub_apply,h3]
    exact congrArg (fun z ↦ z - p x) h2

end RankOne
