module

public import IET.ClockWords
public import IET.ClockBoundary
public import IET.ClockRanks
public import IET.ClockMarginals

/-!
# The spectral clock package

Start with a normalized vector with decaying positive correlations, and
a realizing sequence of integer heights whose rescaled limits are finite.
One subsequence gives the phase law, both coordinate systems, and the
Gram limits for the construction of the local Hilbert space operator.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary
open scoped Topology InnerProductSpace

variable {G : Type*} [AddCommGroup G] [MeasurableSpace Circle] [BorelSpace Circle]

/-- The data of a single realized state, before making choices on the
base of the cocycle. -/
structure Model (σ : Measure Frequency) (h : ℕ → G →+ ℤ) (r : G →+ ℝ) where
  d : Dichotomy h
  s : Scales h r
  ν : Measure (Phase (Full h))
  prob : IsProbabilityMeasure ν
  moments : HasMoments σ h (fullMap h) ν
  frame : Frame s ν

variable {σ : Measure Frequency} {h : ℕ → G →+ ℤ} {r : G →+ ℝ}

instance (X : Model σ h r) : IsProbabilityMeasure X.ν := X.prob

omit [BorelSpace Circle] in
theorem Model.weak [Countable G] [IsProbabilityMeasure σ] (X : Model σ h r) :
    Tendsto (fun n => prelaw σ (h n)) atTop
      (𝓝 (⟨X.ν.map (pull (fullMap h)),inferInstance⟩ : ProbabilityMeasure (Phase G))) :=
  weak_convergence _ X.moments

omit [BorelSpace Circle] in
theorem Model.at_most_one (X : Model σ h r) (hσ : Rajchman σ) :
    {i | axis X.ν (generator X.frame.e i) ≠ uniform ℤ}.Subsingleton :=
  X.moments.at_most_one X.d hσ X.frame.adapted

theorem Model.polynomial_unique (X : Model σ h r) (hσ : Rajchman σ)
    {q : AddMonoidAlgebra ℂ (Fin X.frame.k → ℤ)} (hq : q ≠ 0) :
    ∀ᵐ χ ∂X.ν, evaluation (coords X.frame.e χ) q ≠ 0 :=
  X.moments.polynomial_unique X.d hσ X.frame.adapted hq

theorem extract_model [Countable G] [Module.Finite ℤ G] [IsProbabilityMeasure σ]
    (hσ : Rajchman σ) (sc : Scales h r) :
    ∃ α : ℕ → ℕ, StrictMono α ∧ Nonempty (Model σ (h ∘ α) r) := by
  obtain ⟨α,hα,d,ν,hν,m⟩ := extract_law hσ h
  obtain ⟨F⟩ := m.frame (sc.subseq hα) d hσ
  exact ⟨α,hα,⟨⟨d,sc.subseq hα,ν,hν,m,F⟩⟩⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : H ≃ₗᵢ[ℂ] H) (f : H)

omit [BorelSpace Circle] in
theorem Model.gram (X : Model (dualVectorSpectralMeasure (action U) f) h r) (a b : G) :
    Tendsto (fun n => ⟪action U (.ofAdd (h n a)) f, action U (.ofAdd (h n b)) f⟫_ℂ)
      atTop (𝓝 ⟪phaseVec X.ν (fullMap h a),phaseVec X.ν (fullMap h b)⟫_ℂ) :=
  gram_limit U f X.moments a b

variable {ι : Type*} [Fintype ι]

/-- Specialization to the input supplied by one chart. The scale m
is not required to be one. -/
theorem letter_clock (hn : ‖f‖ = 1)
    (hf : Tendsto (fun n : ℕ => ⟪f,(U.toLinearIsometry ^ n) f⟫_ℂ) atTop (𝓝 0))
    (b : ℕ → ι → ℤ) (a : ℕ → ℝ) (r : ι → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) {m : ℝ} (hm : 0 < m)
    (hr : ∀ i, Tendsto (fun n => a n * (b n i : ℝ)) atTop (𝓝 (m * r i))) :
    ∃ α : ℕ → ℕ, StrictMono α ∧ Nonempty
      (Model (dualVectorSpectralMeasure (action U) f) (fun n => integers (b (α n))) (roof r)) := by
  let _ := vector_probability U f hn
  exact extract_model (vector_rajchman U f hf) (scales_of_letters b a r ha hm hr)

omit [BorelSpace Circle] in
theorem Model.letter_time [DecidableEq ι] {b : ℕ → ι → ℤ} {u : ι → ℝ}
    (X : Model σ (integers ∘ b) (roof u)) (i : ι) :
    clock (roof u) (X.frame.π (X.frame.gain (Pi.single i 1))) = u i :=
  (X.frame.time_gain _).trans (roof_single u i)

end IET.Clock

end
