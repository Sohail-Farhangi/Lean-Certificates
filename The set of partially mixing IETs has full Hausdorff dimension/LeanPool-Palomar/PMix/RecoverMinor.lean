module

public import PMix.NonConcentration
public import PMix.MaximumMinor

/-! # Uniform high-probability recovery of the maximum minor -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory Set PMix.Window
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {M : Square k}
    {ι : Type*} [Fintype ι] {A : ι → Square k}
    {μ : Measure (Flag k δ)} [IsProbabilityMeasure μ] {L : WalkLaw ι (Flag k δ)}

theorem test_cont (z : Flag k δ) :
    Continuous (fun y : Row k × Row k ↦ test y.1 y.2 (blade z)) := by
  simp only [blade,test_cross,dotProduct]
  fun_prop

def growsOn (M : Square k) (ε : ℝ) (z : Flag k δ) : Prop :=
  ε * ‖minors M‖ ≤ ‖cross (first z ᵥ* M) (transverseRow z ᵥ* M)‖

theorem growsOn_meas (M : Square k) (ε δ : ℝ) :
    MeasurableSet {z : Flag k δ | growsOn M ε z} :=
  (isClosed_le continuous_const (((cross_cont k).comp
    (((row_cont M).comp (first_cont k δ)).prodMk
      ((row_cont M).comp (transverse_cont k δ)))).norm)).measurableSet

theorem recover_minor [NeZero k] (hL : L.push μ = μ)
    (hA : ∀ i, Admissible δ (A i))
    (ha : ∀ i, L.move i = advance (hA i)) (h : Separating A)
    {c : ℝ} (hc : c < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : Square k, c < μ.real {z | growsOn M ε z} := by
  obtain ⟨ε,hε,hg⟩ := uniform_nonzero (μ := μ) (pairs_compact k)
    (fun y (z : Flag k δ) ↦ test y.1 y.2 (blade z))
    test_cont (fun y hy ↦ test_null hL hA ha h (pairs_ne hy)) hc
  refine ⟨ε,hε,?_⟩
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

theorem growsOn.flux_ge {ε : ℝ} (hε : 0 < ε) {z : Flag k δ}
    (h : growsOn M ε z) (ha : Admissible δ M) :
    ε * second M ≤ flux M (first z) (transverseRow z) := by
  have hp : 0 < total (first z ᵥ* M) := z.2.1.total_image ha
  have hl := ha.nonneg.upper (x := first z) z.2.1.nonneg
  have he : total (first z) = 1 := z.2.1.total_one
  rw [he,one_mul] at hl
  rw [second,← mul_div_assoc,flux]
  exact (div_le_div_of_nonneg_left (by positivity) hp hl).trans
    (div_le_div_of_nonneg_right h hp.le)

end PMix.Wedge
