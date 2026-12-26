module

public import IET.GainsForward

/-!
# The backward strip bound before Lebesgue decomposition

On the output side, the two starts can lie in different words, but the
rescaled time of each start is bounded by its own parent's height. We
include both the change of lattice and an arbitrary scalar twist in the
finite coefficients. The bound survives averaging and coefficientwise
limits. Passing to the absolutely continuous part of a measure is a
separate issue; coefficientwise convergence is not claimed for that part.
-/

@[expose] public section
noncomputable section

namespace IET.Prefix

open IET.Coefficient AddMonoidAlgebra Filter
open scoped Topology

variable {ι κ Δ Γ : Type*} [AddCommGroup Δ] [AddCommGroup Γ]

/-- Multiply each coefficient by a scalar and add over the fibres of E. -/
def pushSeries (E : Δ →+ Γ) (w : Δ → ℂ) (p : Laurent Δ) : Laurent Γ :=
  ∑ v ∈ p.coeff.support, single (E v) (w v * p.coeff v)

theorem pushSeries_witness (E : Δ →+ Γ) (w : Δ → ℂ) (p : Laurent Δ) (t : Γ)
    (h : (pushSeries E w p).coeff t ≠ 0) : ∃ v, p.coeff v ≠ 0 ∧ E v = t := by
  classical
  simp only [pushSeries, coeff_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨v, hv, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨v, Finsupp.mem_support_iff.mp hv, ?_⟩
  by_contra hne
  exact he (by simp [hne])

variable [Fintype ι] [DecidableEq ι]

/-- Product of a normalized prefix matrix with its adjoint. The weights
may absorb the two row factors, the column weight and the scale factor. -/
def backward (g : ι → Δ) (f : κ → List ι) (p : κ → κ → ι → ℂ) :
    Matrix κ κ (Laurent Δ) :=
  Matrix.of fun k l => ∑ i, p k l i •
    (adjointSeries (polynomial g f l i) * polynomial g f k i)

theorem backward_witness (g : ι → Δ) (f : κ → List ι) (p : κ → κ → ι → ℂ)
    (k l : κ) (v : Δ) (h : (backward g f p k l).coeff v ≠ 0) :
    ∃ (i : ι) (x y : Δ), (i,x) ∈ starts g (f l) 0 ∧ (i,y) ∈ starts g (f k) 0 ∧
      y - x = v := by
  simp only [backward, Matrix.of_apply, coeff_sum, Finsupp.finsetSum_apply,
    coeff_smul_apply, smul_eq_mul] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, pair_witness g f l k i i v (right_ne_zero_of_mul hi)⟩

/-- E sends source indices to the terminal time lattice. The input
clock R scales to the terminal clock r by the expansion factor b. -/
theorem backward_strip (g : ι → Δ) (f : κ → List ι) (p : κ → κ → ι → ℂ)
    (E : Δ →+ Γ) (w : Δ → ℂ) (R : Δ →+ ℝ) (r : Γ →+ ℝ)
    (b H : ℝ) (hb : 0 < b) (hg : ∀ a, 0 < R (g a))
    (hclock : ∀ v, R v = b * r (E v)) (hroof : ∀ k, R (gain g (f k)) ≤ b * H)
    (k l : κ) (t : Γ)
    (h : (pushSeries E w (backward g f p k l)).coeff t ≠ 0) : |r t| ≤ H := by
  obtain ⟨v, hv, rfl⟩ := pushSeries_witness _ _ _ _ h
  obtain ⟨i, x, y, hx, hy, rfl⟩ := backward_witness _ _ _ _ _ _ hv
  have hu := starts_height g R hg (f l) 0 (i,x) hx
  have hz := starts_height g R hg (f k) 0 (i,y) hy
  simp only [map_zero, zero_add] at hu hz
  have ht := hclock (y - x)
  rw [map_sub] at ht
  apply le_of_mul_le_mul_left _ hb
  rw [← abs_of_pos hb, ← abs_mul, abs_of_pos hb, ← ht]
  exact abs_le.mpr ⟨by linarith [hroof l], by linarith [hroof k]⟩

/-- Support in a strip is preserved by finite weighted averages and
their coefficientwise limits, without any pointwise convergence of the
original sequence. -/
theorem strip_of_averaged_limits {β : Type*} (r : Γ →+ ℝ) (H : ℝ) (F : β → Γ → Matrix κ κ ℂ)
    (hF : ∀ a t k l, F a t k l ≠ 0 → |r t| ≤ H)
    (s : ℕ → Finset β) (c : ℕ → β → ℂ) (J : Γ → Matrix κ κ ℂ)
    (hJ : ∀ t k l, Tendsto (fun n => ∑ a ∈ s n, c n a * F a t k l)
      atTop (𝓝 (J t k l))) (t : Γ) (ht : J t ≠ 0) : |r t| ≤ H := by
  have hex : ∃ k l, J t k l ≠ 0 := by
    by_contra! hz
    exact ht (Matrix.ext fun k l => hz k l)
  obtain ⟨k, l, hk⟩ := hex
  obtain ⟨n, hn⟩ := ((hJ t k l).eventually_ne hk).exists
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact hF a t k l (right_ne_zero_of_mul ha)

end IET.Prefix

end
