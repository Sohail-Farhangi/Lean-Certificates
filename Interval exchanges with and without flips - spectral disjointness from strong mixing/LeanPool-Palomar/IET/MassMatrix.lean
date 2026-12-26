module

public import IET.MassUnique
public import IET.MassExist
public import IET.MassTransport
public import IET.MassShift
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Lifting the trace estimate to a matrix density -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction Matrix ComplexConjugate

variable {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  {μ : Measure X} {l : Filter ℕ} {D : ℕ → X → Matrix ι ι ℂ} {J : X → Matrix ι ι ℂ}

/-- Simultaneous weak limits of all entries of the averaged matrices.
The density J represents only their absolutely continuous components. -/
def MatrixAC (μ : Measure X) (l : Filter ℕ) (D : ℕ → X → Matrix ι ι ℂ)
    (J : X → Matrix ι ι ℂ) : Prop :=
  ∀ i j, AC μ l (cAvg (fun n x => D n x i j)) (fun x => J x i j)

/-- Uniform entrywise L¹ bounds yield a matrix-valued density. -/
theorem exists_matrix_ac [T2Space X] [CompactSpace X] [IsFiniteMeasure μ]
    (u : Ultrafilter ℕ) (hi : ∀ i j n, Integrable (fun x => D n x i j) μ)
    {C : ℝ} (hb : ∀ i j n, (∫ x, ‖D n x i j‖ ∂μ) ≤ C) :
    ∃ J : X → Matrix ι ι ℂ, MatrixAC μ u D J := by
  choose f hf using fun i j => exists_ac u (cAvg_integrable (hi i j))
    (cAvg_integral_le (hi i j) (hb i j))
  exact ⟨fun x => Matrix.of fun i j => f i j x, hf⟩

variable [Fintype ι]

theorem MatrixAC.trace (hJ : MatrixAC μ l D J) {g : ℕ → X → ℝ}
    (ht : ∀ n, ∀ᵐ x ∂μ, (D n x).trace = g n x) :
    AC μ l (fun n x => avg g n x) (fun x => (J x).trace) := by
  apply (AC.sum Finset.univ (fun i => hJ i i)).congr _ .rfl
  intro n
  filter_upwards [ae_all_iff.mpr ht] with x hx
  unfold cAvg avg
  rw [← Finset.sum_div, Finset.sum_comm]
  have he (m : ℕ) : ∑ i, D m x i i = (g m x : ℂ) := hx m
  simp only [he, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_add, Nat.cast_one]

/-- The limit density has positive real trace integral, by uniqueness
of the absolutely continuous component for the scalar trace. -/
theorem MatrixAC.trace_pos [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [IsProbabilityMeasure μ] {u : Ultrafilter ℕ} (hJ : MatrixAC μ u D J)
    {f g : ℕ → X → ℝ} {a d : ℝ} (ha : 0 < a)
    (hf : ∀ n, Integrable (f n) μ) (hg : ∀ n, Integrable (g n) μ)
    (hl : ∀ n, a ≤ ∫ x, f n x ∂μ) (hu : ∀ n, (∫ x, g n x ∂μ) ≤ d)
    (hs : ∀ n, ∀ᵐ x ∂μ, f n x ^ 2 ≤ g n x)
    (ht : ∀ n, ∀ᵐ x ∂μ, (D n x).trace = g n x) :
    0 < ∫ x, (J x).trace.re ∂μ := by
  have hp (n : ℕ) : 0 ≤ᵐ[μ] g n := (hs n).mono fun _ hx => (sq_nonneg _).trans hx
  have hd : 0 ≤ d := (integral_nonneg_of_ae (hp 0)).trans (hu 0)
  obtain ⟨ν, _, hc⟩ := compact_limit u (avg_integrable hg) (avg_nonneg hp)
    (avg_integral_le hg hu)
  have he := (hJ.trace ht).unique (hc.ac (avg_integrable hg) (avg_nonneg hp))
  refine (limit_density_positive ha hd hf hg hl hu hs hc).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [he] with x hx
  exact (congrArg Complex.re hx).symm

end IET.Mass
end
