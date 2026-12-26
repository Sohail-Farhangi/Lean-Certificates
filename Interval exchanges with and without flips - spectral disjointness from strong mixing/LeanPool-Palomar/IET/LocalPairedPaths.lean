module

public import IET.LocalAdjunction

/-! # A matrix field and exact pairing on the actual chart paths

This is the output of §§2–4. The marked space here is not an
auxiliary probability space with unspecified dynamics: all its
objects are obtained from the original chart process.
-/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics.Mark

open IET.Clock IET.Boundary IET.Prefix IET.Hierarchy Filter MeasureTheory Set Mixing ProbabilityTheory
open scoped Topology Classical Matrix ComplexOrder

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N k a t : ℕ} (M : Mark T ι σ m c N k a t)

local notation "Ω" => X T ι σ m c N
local notation "Y" => Phase (Lattice a)
local notation "H" => Phase (Lattice t)

local instance (k : ℕ) : Countable (Multiplicative (Lattice k)) :=
  Multiplicative.ofAdd.surjective.countable


local instance : Countable (Change ι) := countable_automorphisms

local instance : StandardBorelSpace Y := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric _
  infer_instance

variable [Fact (0 < c)]

local notation "Λ" => Clock.uniform (Lattice t)

/-- Positive matrix density, invariant normalization, and exact
pairing with all tower displacement tests. -/
structure Pairing (μ : Measure Ω) (L : ℝ) where
  G : (Ω × Y) × H → Matrix ι ι ℂ
  mass : Ω × Y → ℂ
  integrable : ∀ i j, Integrable (fun p => G p i j) ((μ ⊗ₘ M.kernel).prod Λ)
  nonzero : 0 < (μ ⊗ₘ M.kernel).prod Λ {p | G p ≠ 0}
  psd : ∀ᵐ p ∂(μ ⊗ₘ M.kernel).prod Λ, (G p).PosSemidef
  covariance : ∀ᵐ p ∂(μ ⊗ₘ M.kernel).prod Λ, ∀ n : ℕ,
    G (M.skew^[n] p) = M.F n p * G p * (M.F n p)ᴴ
  strip : ∀ᵐ z ∂μ ⊗ₘ M.kernel, ∀ v,
    matrixCoeff Λ (fun χ => G (z,χ)) v ≠ 0 → |M.clock z.1 v| ≤ L
  measurable : Measurable mass
  trace : mass =ᵐ[μ ⊗ₘ M.kernel] Mass.fibreMass Λ (fun p => (G p).trace)
  invariant : ∀ᵐ z ∂μ ⊗ₘ M.kernel, mass (M.S z) = mass z
  positive : ∀ᵐ x ∂μ, 0 < M.kernel x {y | 0 < (mass (x,y)).re}
  paired : ∀ᵐ z ∂μ ⊗ₘ M.kernel, 0 < (mass z).re →
    ∀ P : Mass.Presentation (Fin k) M.r M.S M.skew M.F z, P.Paired Λ G (mass z)

set_option maxHeartbeats 1500000 in
theorem paired [MeasurableSpace Circle] [BorelSpace Circle] [IsProbabilityMeasure σ]
    [Nonempty ι] [CompactSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : Rajchman σ) (hμ : Ergodic shift μ) (hg : ∀ᵐ x ∂μ, M.Good x)
    (hb : ∀ x : Ω, Tendsto (dilation x) atTop atTop)
    {L : ℝ} (hH : 0 ≤ L) (hL : ∀ x : Ω, ∀ i, (state x).r i ≤ L)
    (hadj : ∀ x : Ω, Nonempty (Mass.AdjointData (law x) (original x))) :
    Nonempty (M.Pairing μ L) := by
  let _ : TopologicalSpace.MetrizableSpace Ω := Dynamics.metrizable
  let _ : MetricSpace Ω := TopologicalSpace.metrizableSpaceMetric _
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric _
  have hr := Good.all_ae hμ.toMeasurePreserving hg
  have he : Ergodic shift (μ ⊗ₘ M.kernel).fst := by rw [Measure.fst_compProd]; exact hμ
  obtain ⟨G,d,hG,hpos,hpsd,hcov,hstrip,hm,hc,hinv,hcp,hpair⟩ :=
    Mass.Cells.paired (Fin k) (M.S_preserving hμ.toMeasurePreserving hg) he
      (.of_forall M.S_first) (M.skew_preserves hμ.toMeasurePreserving hg)
      (.of_forall M.F_zero) (fun n => .of_forall (M.F_succ n)) M.measurable_F M.r M.cells
      hH (M.presentations_ae hr hb hL) (M.adjoints_ae hd hr hadj)
  refine ⟨⟨G,d,hG,hpos,hpsd,hcov,hstrip,hm,hc,hinv,?_,hpair⟩⟩
  rw [Measure.fst_compProd] at hcp
  filter_upwards [hcp, condKernel_compProd μ M.kernel] with x hx hk
  rw [← hk]
  exact hx

end IET.Chart.Dynamics.Mark
end
