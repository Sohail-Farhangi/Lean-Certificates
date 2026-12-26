module

public import IET.MassProduct
public import IET.MassDisintegrate

/-! # Using the adjoint estimate on the joint phase measure

The nonzero adjoint vector lives over the full joint law of twist
and Haar phase conditional on the state. This argument makes no
positivity assumption separately on every twist fibre.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate

variable {X Y W ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
  [StandardBorelSpace Y] [Nonempty Y]
  {η : Measure (X × Y)} [IsProbabilityMeasure η] {m : Measure W} [IsProbabilityMeasure m]

def slice {E : Type*} (f : (X × Y) × W → E) (x : X) (p : Y × W) : E :=
  f ((x, p.1), p.2)

theorem slice_integrable {f : (X × Y) × W → ℝ} (hm : Measurable f)
    (hi : Integrable f (η.prod m)) :
    ∀ᵐ x ∂η.fst, Integrable (slice f x) ((η.condKernel x).prod m) := by
  have h : ∀ᵐ z ∂(η.fst ⊗ₘ η.condKernel), Integrable (fun w => f (z, w)) m := by
    rw [η.disintegrate _]
    exact hi.prod_right_ae
  filter_upwards [Measure.ae_ae_of_ae_compProd h, hi.integral_norm_prod_left.condKernel_ae]
    with x hx hi'
  have hs : Measurable (slice f x) :=
    hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact (integrable_prod_iff hs.aestronglyMeasurable).mpr ⟨hx, hi'⟩

variable [Fintype ι]

/-- Exact local data coming from the adjoint of one averaging operator.
The same k is used at all depths, without a statewise choice function. -/
structure AdjointData (ν : Measure W) (F : ℕ → W → Matrix ι ι ℂ) where
  B : ℕ → W → Matrix ι ι ℂ
  w : ℕ → ι → ℝ
  v : ι → ℝ
  b : ℕ → ℝ
  δ : ℝ
  C : ℝ
  k : ι → Lp ℂ 2 ν
  kn : ℕ → ι → Lp ℂ 2 ν
  pos : ∀ n, 0 < b n
  widths : ∀ i, 0 < v i
  lower : 0 < δ
  ratios : ∀ n i j, δ * v i ≤ w n j
  nonzero : ∃ i, k i ≠ 0
  identity : ∀ n, ∀ᵐ x ∂ν, ∀ i, k i x = ∑ j, conj (B n x j i) * kn n j x
  bound : ∀ n, b n * ∑ j, ‖kn n j‖ ^ 2 ≤ C
  realize : ∀ n, ∀ᵐ x ∂ν, F n x = normalized (B n x) (w n) v (b n)

theorem AdjointData.lower_bound {F : ℕ → W → Matrix ι ι ℂ} (A : AdjointData m F)
    (hi : ∀ n, Integrable (fun x => frob (F n x)) m) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ x, frob (F n x) ∂m := by
  have he (n : ℕ) : (fun x => frob (F n x)) =ᵐ[m]
      (fun x => frob (normalized (A.B n x) (A.w n) A.v (A.b n))) :=
    (A.realize n).mono fun _ h => congrArg frob h
  obtain ⟨a, ha, hl⟩ := normalized_lower A.B A.k A.kn A.pos A.widths A.lower A.ratios
    A.nonzero A.identity A.bound (fun n => (hi n).congr (he n))
  exact ⟨a, ha, fun n => (hl n).trans_eq (integral_congr_ae (he n)).symm⟩

/-- The joint phase law is the twist disintegration times Haar. -/
theorem joint_lower {F : ℕ → (X × Y) × W → Matrix ι ι ℂ}
    (hm : ∀ n i j, Measurable (fun p => F n p i j))
    (hi : ∀ n, Integrable (fun p => frob (F n p)) (η.prod m))
    (hA : ∀ᵐ x ∂η.fst, Nonempty
      (AdjointData ((η.condKernel x).prod m) (fun n => slice (F n) x))) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ p, frob (F n p) ∂η.prod m := by
  let g (n : ℕ) (x : X) := ∫ y, ∫ w, frob (F n ((x, y), w)) ∂m ∂η.condKernel x
  have hg (n : ℕ) : Integrable (g n) η.fst := (hi n).integral_prod_left.integral_condKernel
  have hx : ∀ᵐ x ∂η.fst, ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ g n x := by
    filter_upwards [hA, ae_all_iff.mpr fun n =>
      slice_integrable (frob_measurable (hm n)) (hi n)] with x A hx
    obtain ⟨a, ha, hl⟩ := A.some.lower_bound hx
    exact ⟨a, ha, fun n => (hl n).trans_eq (integral_prod _ (hx n))⟩
  obtain ⟨a, ha, hl⟩ := global_lower hg hx
  refine ⟨a, ha, fun n => (hl n).trans_eq ?_⟩
  exact (Measure.integral_condKernel (hi n).integral_prod_left).trans
    (integral_prod _ (hi n)).symm

end IET.Mass
end
