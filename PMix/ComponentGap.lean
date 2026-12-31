module

public import PMix.ComponentEnergy

/-! # A summable mean bound from the parallelogram identity -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

variable [IsProbabilityMeasure μ] {n : ℕ}

theorem sq_int (hf : Average T A f)
    (hm : ∀ i, Measurable (T i)) (ha : MeasurableSet A) :
    Integrable (fun x ↦ (f x)^2) μ := by
  apply (hf.integrable (μ := μ) hm ha).mono' ((hf.meas hm ha).pow_const _).aestronglyMeasurable
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [(hf.bounds x).1,(hf.bounds x).2]

theorem Near.gap (hf : Near μ T A n f) (hg : Near μ T A n g)
    (hm : ∀ i, Measurable (T i)) (ha : MeasurableSet A) :
    ∫ x, |f x - g x| ∂μ ≤ 3 * toll n := by
  let d := toll n
  have hd : 0 < d := toll_pos n
  have h := hf.avg.half hg.avg
  have hp (x) : (2*d)*|f x-g x| + 4*((f x+g x)/2)^2 ≤
      2*(f x)^2 + 2*(g x)^2 + d^2 := by
    nlinarith only [sq_nonneg (d - |f x-g x|),sq_abs (f x-g x)]
  have hi := (((hf.avg.integrable (μ := μ) hm ha).sub
    (hg.avg.integrable hm ha)).abs.const_mul (2*d))
  have hj := (sq_int (μ := μ) h hm ha).const_mul 4
  have hk := (sq_int (μ := μ) hf.avg hm ha).const_mul 2
  have hl := (sq_int (μ := μ) hg.avg hm ha).const_mul 2
  have he := integral_mono (hi.add hj) ((hk.add hl).add (integrable_const (d^2))) hp
  rw [integral_add' hi hj,integral_add' (hk.add hl) (integrable_const _),integral_add' hk hl,
    integral_const,probReal_univ,one_smul] at he
  simp only [integral_const_mul,Pi.sub_apply] at he
  have hb := above (μ := μ) h
  have hx := hf.low
  have hy := hg.low
  unfold energy at hx hy hb
  change _ ≤ 3 * d
  change _ ≤ _ + d^2 at hx hy
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [he,hb,hx,hy,sq_nonneg d]

end PMix.Components
