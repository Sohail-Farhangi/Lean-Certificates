module

public import PMix.LogMean

/-! # Stationary drift under qualitative nonconcentration -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory Set
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} [NeZero k] {J M : Square k} {δ : ℝ}
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {p v : X → Row k}

structure Placed (δ : ℝ) (x y : Row k) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  total_one : total x = 1
  spread : Spread x δ
  unit : ‖cross x y‖ = 1

def average (μ : Measure X) (p v : X → Row k) (M : Square k) :=
  ∫ x, Real.log (flux M (p x) (v x)) ∂μ

def capFactor (J : Square k) (δ : ℝ) := 2 * factor J δ * k

theorem capFactor_pos (J : Square k) (hδ : 0 < δ) : 0 < capFactor J δ := by
  have hk : 0 < k := NeZero.pos k
  have hf := factor_pos J hδ
  unfold capFactor
  positivity

theorem average_bounds (hJ : Jᵀ = -J) (hu : IsUnit J) (hδ : 0 < δ)
    (hM : Controlled J δ M) (h : ∀ x, Placed δ (p x) (v x))
    (hor : ∀ᵐ x ∂μ, pair J (v x) (p x) = 0)
    (hi : Integrable (fun x ↦ Real.log (flux M (p x) (v x))) μ)
    (hpos : ∀ x, 0 < flux M (p x) (v x))
    {ε : ℝ} (hε : 0 < ε)
    (ht : ∃ s, MeasurableSet s ∧ 3/4 ≤ μ.real s ∧
      ∀ x ∈ s, ε * second M ≤ flux M (p x) (v x)) :
    let F := Real.log (capFactor J δ)
    (Real.log ε - F)/2 ≤ average μ p v M ∧
    Real.log (second M) ≤ 2 * average μ p v M + (F - 3 * Real.log ε) / 2 := by
  have hv : ∀ᵐ x ∂μ, 1 ≤ capFactor J δ * flux M (p x) (v x) * second M := by
    filter_upwards [hor] with x hx
    exact hM.symp.transverse hJ hu hδ (h x).nonneg (h x).total_one (h x).spread
      hM.nonneg hM.pos (h x).unit hx
  have hq : 0 < second M := by
    obtain ⟨x,hx⟩ := hv.exists
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hx)
      (mul_pos (capFactor_pos _ hδ) (hpos x)).le
  obtain ⟨s,hs,hp,hb⟩ := ht
  obtain ⟨h₁,h₂⟩ := Window.log_mean hi hpos (capFactor_pos _ hδ) hq hε hv hs hp hb
  dsimp only [average]
  constructor <;> linarith only [h₁,h₂]

theorem stationary_growth {ι : Type*} [Fintype ι] {A : ι → Square k} {w : ι → ℝ} {a : ℝ}
    (hJ : Jᵀ = -J) (hu : IsUnit J) (hδ : 0 < δ)
    (hA : ∀ l, Controlled J δ (multiply A l))
    (high : ∀ C : ℝ, ∃ l, C < second (multiply A l))
    (h : ∀ x, Placed δ (p x) (v x))
    (hor : ∀ᵐ x ∂μ, pair J (v x) (p x) = 0)
    (hi : ∀ l, Integrable (fun x ↦ Real.log (flux (multiply A l) (p x) (v x))) μ)
    (hpos : ∀ l x, 0 < flux (multiply A l) (p x) (v x))
    {ε : ℝ} (hε : 0 < ε)
    (ht : ∀ l, ∃ s, MeasurableSet s ∧ 3/4 ≤ μ.real s ∧
      ∀ x ∈ s, ε * second (multiply A l) ≤ flux (multiply A l) (p x) (v x))
    (hstep : Window.StepMean w (fun l ↦ average μ p v (multiply A l)) a) :
    0 < a := by
  have hh (l) := average_bounds hJ hu hδ (hA l) h hor (hi l) (hpos l) hε (ht l)
  apply strict_drift hJ hu hδ hA high hstep
  · refine ⟨(Real.log ε - Real.log (capFactor J δ))/2,?_⟩
    rintro _ ⟨l,rfl⟩
    exact (hh l).1
  · intro C
    refine ⟨Real.exp (2*C + (Real.log (capFactor J δ) - 3 * Real.log ε)/2),?_⟩
    intro l hl
    rcases (hA l).nonneg.second_ge.eq_or_lt with hz|hz
    · exact hz.symm.trans_le (Real.exp_pos _).le
    rw [← Real.log_le_iff_le_exp hz]
    exact (hh l).2.trans (by gcongr)

end PMix.Wedge
