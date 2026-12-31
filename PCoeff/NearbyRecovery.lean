module

public import PCoeff.NearbyRobust
public import PCoeff.GroupingDrift
public import PMix.RecoverMinor

/-! # Uniform recovery across the entire perturbed family -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Matrix PMix.Window PMix.Tree PMix.Fixed.Nearby
open scoped Matrix
namespace PMix.Wedge.Wide

variable {k : ℕ} {δ : ℝ} {ι : Type*} [Fintype ι] {A : ι → Square k}
  (h : Wide A δ) (P : Dictionary ι)

theorem recovery [NeZero k] :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ μ ν : ProbabilityMeasure (Flag k δ),
      Blend (h.walk P) ρ μ ν → ∀ M : Square k,
        3/4 < (μ : Measure (Flag k δ)).real {z | growsOn M ε z} := by
  have hc : (3:ℝ)/4 < 1 := by norm_num
  have hf : Continuous (Function.uncurry
      (fun y : Row k × Row k ↦ fun z : Flag k δ ↦ test y.1 y.2 (blade z))) := by
    simp only [blade,test_cross,dotProduct]
    unfold first transverseRow
    fun_prop
  obtain ⟨ρ,hρ,hs,ε,hε,hg'⟩ := robust (h.walk P) (pairs_compact k) _ hf
    (fun _ hm y hy ↦ test_null hm h.adm (fun _ ↦ rfl) h.sep (pairs_ne hy))
    (by norm_num) hc
  refine ⟨ρ,hρ,hs,ε,hε,?_⟩
  intro μ ν hm
  have hg := hg' μ ν hm
  intro M
  rcases (norm_nonneg (minors M)).eq_or_lt with hz|hp
  · have hs : {z : Flag k δ | growsOn M ε z} = univ := by
      ext z
      simp only [mem_ofPred,growsOn,← hz,mul_zero,mem_univ,iff_true]
      exact norm_nonneg _
    rw [hs,probReal_univ]
    exact hc
  obtain ⟨y,hy,he⟩ := normalized_minor hp
  apply lt_of_lt_of_le (hg y hy)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change ε * ‖minors M‖ ≤ ‖cross (first z ᵥ* M) (transverseRow z ᵥ* M)‖
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hz hp.le).trans (he _ _)


end PMix.Wedge.Wide
