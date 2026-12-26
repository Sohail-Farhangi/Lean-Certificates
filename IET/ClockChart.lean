module

public import IET.ClockFrame
public import IET.ClockCompact
public import IET.Endomorphism

/-!
# The clock on an alphabet, starting from a unit vector

Only the integer letter heights and their rescaled convergence enter here.
In particular this does not assume that the rescaled area equals one.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary
open scoped Topology InnerProductSpace

variable {ι G : Type*} [Fintype ι] [AddCommGroup G]

def integers (b : ι → ℤ) : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i * b i
  map_zero' := by simp
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]

def roof (r : ι → ℝ) : (ι → ℤ) →+ ℝ where
  toFun a := ∑ i, (a i : ℝ) * r i
  map_zero' := by simp
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]

theorem integers_single [DecidableEq ι] (b : ι → ℤ) (i : ι) :
    integers b (Pi.single i 1) = b i := by
  change ∑ j, (Pi.single i 1 : ι → ℤ) j * b j = b i
  simp [Pi.single_apply]

theorem roof_single [DecidableEq ι] (r : ι → ℝ) (i : ι) :
    roof r (Pi.single i 1) = r i := by
  change ∑ j, ((Pi.single i 1 : ι → ℤ) j : ℤ) * (r j : ℝ) = r i
  simp [Pi.single_apply]

theorem scales_of_letters (b : ℕ → ι → ℤ) (a : ℕ → ℝ) (r : ι → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) {m : ℝ} (hm : 0 < m)
    (hr : ∀ i, Tendsto (fun n => a n * (b n i : ℝ)) atTop (𝓝 (m * r i))) :
    Scales (integers ∘ b) (roof r) := by
  refine ⟨fun n => a n / m, by simpa using ha.div_const m,?_⟩
  intro x
  have hs (i : ι) : Tendsto (fun n => (x i : ℝ) * (a n * (b n i : ℝ) / m))
      atTop (𝓝 ((x i : ℝ) * r i)) := by
    simpa only [mul_div_cancel_left₀ _ hm.ne'] using ((hr i).div_const m).const_mul (x i : ℝ)
  apply (tendsto_finsetSum Finset.univ (fun i _ => hs i)).congr'
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply,integers,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : H ≃ₗᵢ[ℂ] H) (f : H)

theorem vector_probability (hf : ‖f‖ = 1) :
    IsProbabilityMeasure (dualVectorSpectralMeasure (action U) f) := by
  constructor
  rw [dualVectorSpectralMeasure_univ,hf]
  simp

theorem vector_rajchman
    (hf : Tendsto (fun n : ℕ => ⟪f,(U.toLinearIsometry ^ n) f⟫_ℂ) atTop (𝓝 0)) :
    Rajchman (dualVectorSpectralMeasure (action U) f) := by
  apply rajchman_of_positive_time
  simpa only [spectralFourier_dualVectorSpectralMeasure,action_nat] using hf

variable [MeasurableSpace Circle] [BorelSpace Circle]

/-- The common subsequence, law, weak convergence, Gram convergence
and both phase parametrizations on that same sequence. -/
theorem realize [Countable G] [Module.Finite ℤ G] (h : ℕ → G →+ ℤ) (r : G →+ ℝ)
    (sc : Scales h r) (hn : ‖f‖ = 1)
    (hf : Tendsto (fun n : ℕ => ⟪f,(U.toLinearIsometry ^ n) f⟫_ℂ) atTop (𝓝 0)) :
    let σ := dualVectorSpectralMeasure (action U) f
    letI := vector_probability U f hn
    ∃ α : ℕ → ℕ, StrictMono α ∧ Dichotomy (h ∘ α) ∧
      ∃ (s : Scales (h ∘ α) r) (ν : Measure (Phase (Full (h ∘ α)))) (_ : IsProbabilityMeasure ν),
        HasMoments σ (h ∘ α) (fullMap (h ∘ α)) ν ∧ Nonempty (Frame s ν) ∧
        Tendsto (fun n => prelaw σ (h (α n))) atTop
          (𝓝 (⟨ν.map (pull (fullMap (h ∘ α))),inferInstance⟩ : ProbabilityMeasure (Phase G))) ∧
        ∀ a b, Tendsto
          (fun n => ⟪action U (.ofAdd (h (α n) a)) f, action U (.ofAdd (h (α n) b)) f⟫_ℂ)
          atTop (𝓝 ⟪phaseVec ν (fullMap (h ∘ α) a),phaseVec ν (fullMap (h ∘ α) b)⟫_ℂ) := by
  let _ := vector_probability U f hn
  have hσ := vector_rajchman U f hf
  obtain ⟨α,hα,d,ν,hν,m⟩ := extract_law hσ h
  have s := sc.subseq hα
  exact ⟨α,hα,d,s,ν,hν,m,m.frame s d hσ,weak_convergence _ m,gram_limit U f m⟩

end IET.Clock

end
