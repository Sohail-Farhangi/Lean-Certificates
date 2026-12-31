module

public import PCoeff.BoostLower
public import PCoeff.BoostBounds

/-! # Arbitrarily high stationary drift with a fixed proportion of long symbols -/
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

def Fast (A : ι → Square k) (δ T : ℝ) (P : Dictionary ι) : Prop :=
  ∀ (h : Wide A δ) (μ : ProbabilityMeasure (Flag k δ)), (h.walk P).push μ = μ →
    T ≤ mean (h.walk P) μ A

theorem driver [NeZero k] (h : Wide A δ) {J : Square k} (hs : Jᵀ = -J)
    (hu : IsUnit J) (hj : ∀ i, Preserves J (A i)) :
    ∃ (ρ : ℝ) (hp : 0 < ρ) (hl : ρ < 1), ∀ T : ℝ, ∃ t : ℝ,
      ∀ {η : Type} [Fintype η] (Q : Dictionary η) (D : η → Square k),
      (∀ j, Preserves J (D j)) → (∀ j, t < second (D j)) →
      Fast (Sum.elim A D) δ T (mix P Q hp hl) := by
  obtain ⟨ρ,hρ,h₁,ε,hε,he⟩ := h.recovery P
  refine ⟨ρ,hρ,h₁,fun T ↦ ?_⟩
  let F := log (capFactor J δ)
  let a := (log ε - F)/2
  let b := (T - (1-ρ)*a)/ρ
  refine ⟨exp (2*b+(F-3*log ε)/2),?_⟩
  intro η _ Q D hd ht H μ hm
  obtain ⟨ν,hν⟩ := near P Q hρ h₁ h H hm
  have hh := bounds _ H hs hu (fun i ↦ by cases i; exact hj _; exact hd _) hm hε (he μ ν hν)
  have ht' : (1-ρ)*a + ρ*b = T := by
    unfold b
    rw [mul_div_cancel₀ _ hρ.ne']
    ring
  rw [← ht']
  refine lower P Q hρ h₁ (fun i ↦ ∫ z, increment (Sum.elim A D i) z
    ∂(μ : Measure (Flag k δ))) (fun i ↦ (hh (.inl i)).1) ?_
  intro i
  have hv := (hh (.inr i)).2
  have hz := Real.log_lt_log (exp_pos _) (ht i)
  rw [Real.log_exp] at hz
  dsimp only [Sum.elim_inr,F] at *
  linarith only [hv,hz]

end PMix.Fixed.Boost
