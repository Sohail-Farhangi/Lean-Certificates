module

public import PMix.Isotropic
public import PMix.StepMean

/-! # Strict positivity of stationary transverse drift -/
@[expose] public section
noncomputable section
open Matrix Finset MeasureTheory PMix.Window
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {M N : Square k} {ι : Type*} [Fintype ι]
    {A : ι → Square k} {L : WalkLaw ι (Flag k δ)}
    {μ : Measure (Flag k δ)} [IsProbabilityMeasure μ]


/-- The expanding-word and finite-family tests are algebraic hypotheses;
this conclusion does not use a multiplicative ergodic theorem or a
simplicity theorem for iid products. -/
theorem mean_positive [NeZero k] (hL : L.push μ = μ)
    (hA : ∀ i, Admissible δ (A i)) (ha : ∀ i, L.move i = advance (hA i))
    (h : Separating A) (hJ : Jᵀ = -J) (hu : IsUnit J) (ht : Transverse J)
    (hδ : 0 < δ) (hd : δ * k ≤ 1)
    (hs : ∀ i, Preserves J (A i)) (hg : ∀ i j, 2 ≤ total ((A i).row j))
    (high : ∀ C : ℝ, ∃ w, C < second (multiply A w)) :
    0 < mean L μ A := by
  obtain ⟨ε,hε,hh⟩ := recover_minor hL hA ha h (c := 3/4) (by norm_num)
  have hor := link_zero hL hA ha h hJ hu ht hδ hd hs hg
  refine stationary_growth hJ hu hδ (fun l ↦ (Admissible.words hA l).controlled (Preserves.words hs l) hd) high (p := first) (v := transverseRow)
    (fun z ↦ z.2.1) hor (fun l ↦ increment_integrable (Admissible.words hA l) μ)
    (fun l z ↦ z.2.1.flux_pos (Admissible.words hA l)) hε ?_ (step_mean hL hA ha)
  intro l
  exact ⟨_,growsOn_meas _ _ _,(hh _).le,fun _ hz ↦
    growsOn.flux_ge hε hz (Admissible.words hA l)⟩

end PMix.Wedge
