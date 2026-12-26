module

public import IET.MassConstruction
public import IET.MassPositivity
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Positive semidefiniteness of the matrix density -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction ComplexConjugate ComplexOrder Matrix

variable {X ι : Type*} [Fintype ι]

theorem quadratic_entry (B : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (B *ᵥ v) = ∑ j, ∑ i, (conj (v i) * v j) * B i j := by
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  change conj (v i) * (B i j * v j) = _
  ring

theorem cAvg_nonneg {g : ℕ → X → ℂ} {x : X} (h : ∀ n, 0 ≤ g n x) (n : ℕ) :
    0 ≤ cAvg g n x := by
  have he : cAvg g n x = (avg (fun m t => ‖g m t‖) n x : ℂ) := by
    unfold cAvg avg
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum,
      Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one]
    congr 1
    exact Finset.sum_congr rfl fun m _ => Complex.eq_coe_norm_of_nonneg (h m)
  rw [he, Complex.zero_le_real]
  unfold avg
  positivity

variable [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [TopologicalSpace.MetrizableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {D : ℕ → X → Matrix ι ι ℂ} {J : X → Matrix ι ι ℂ}

theorem MatrixAC.hermitian {l : Filter ℕ} [l.NeBot] (hJ : MatrixAC μ l D J)
    (hp : ∀ n, ∀ᵐ x ∂μ, (D n x).IsHermitian) :
    ∀ᵐ x ∂μ, (J x).IsHermitian := by
  have he (i j : ι) :
      (fun x => conj (J x j i)) =ᵐ[μ] (fun x => J x i j) := by
    apply AC.unique (((hJ j i).conjugate).congr _ .rfl) (hJ i j)
    intro n
    filter_upwards [ae_all_iff.mpr hp] with x hx
    have he (m : ℕ) : conj (D m x j i) = D m x i j := (hx m).apply i j
    simp only [cAvg, map_div₀, map_sum, map_natCast, he]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with x hx
  exact Matrix.ext hx

variable [CompactSpace X] {u : Ultrafilter ℕ}

theorem MatrixAC.quadratic (hJ : MatrixAC μ u D J)
    (hp : ∀ n, ∀ᵐ x ∂μ, (D n x).PosSemidef) (v : ι → ℂ) :
    ∀ᵐ x ∂μ, 0 ≤ star v ⬝ᵥ (J x *ᵥ v) := by
  let γ (i j : ι) : X →ᵇ ℂ := BoundedContinuousFunction.const X (conj (v i) * v j)
  have hc : AC μ u (cAvg (fun n x => star v ⬝ᵥ (D n x *ᵥ v)))
      (fun x => star v ⬝ᵥ (J x *ᵥ v)) := by
    simp only [quadratic_entry]
    exact hJ.linear γ
  apply hc.nonneg
  intro n
  filter_upwards [ae_all_iff.mpr hp] with x hx
  exact cAvg_nonneg (g := fun m t => star v ⬝ᵥ (D m t *ᵥ v))
    (fun m => (hx m).dotProduct_mulVec_nonneg v) n

/-- A countable dense set of constant vectors suffices for a common
almost-everywhere positivity statement. -/
theorem MatrixAC.positive (hJ : MatrixAC μ u D J)
    (hp : ∀ n, ∀ᵐ x ∂μ, (D n x).PosSemidef) :
    ∀ᵐ x ∂μ, (J x).PosSemidef := by
  have hh := hJ.hermitian fun n => (hp n).mono fun _ hx => hx.isHermitian
  let v := TopologicalSpace.denseSeq (ι → ℂ)
  have hd : DenseRange v := TopologicalSpace.denseRange_denseSeq _
  filter_upwards [hh, ae_all_iff.mpr fun n => hJ.quadratic hp (v n)] with x hx hq
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hx
  intro w
  refine hd.induction_on (p := fun z => 0 ≤ star z ⬝ᵥ (J x *ᵥ z)) w ?_ hq
  apply isClosed_le continuous_const
  simp only [quadratic_entry]
  fun_prop

theorem MatrixAC.backward_positive {T : X ≃ₜ X} {F : ℕ → X → Matrix ι ι ℂ}
    (hJ : MatrixAC μ u (backward T F) J) :
    ∀ᵐ x ∂μ, (J x).PosSemidef :=
  hJ.positive fun _ => .of_forall fun _ => Matrix.posSemidef_self_mul_conjTranspose _

end IET.Mass
end
