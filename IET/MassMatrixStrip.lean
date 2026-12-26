module

public import IET.MassStrip
public import IET.MassTheorem

/-! # Strip inheritance by every backward matrix entry -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction Matrix

variable {Z Γ ι : Type*} [AddCommGroup Γ] [Countable Γ]

local instance : Countable (Multiplicative Γ) := Multiplicative.ofAdd.surjective.countable

variable [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
  [TopologicalSpace.MetrizableSpace Z] [CompactSpace Z]
  {η : Measure Z} {m : Measure (Phase Γ)}
  [IsFiniteMeasure η] [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
  {u : Ultrafilter ℕ} {g : ℕ → Z × Phase Γ → ℂ} {k : Z × Phase Γ → ℂ}

theorem AC.strip (hg : AC (η.prod m) u g k)
    {d : ℝ} (hb : ∀ n, (∫ p, ‖g n p‖ ∂η.prod m) ≤ d)
    (r : Z → Γ →+ ℝ) (hr : ∀ v, Continuous (fun z => r z v))
    {H : ℝ} (hH : 0 ≤ H) (hs : ∀ n, ∀ᵐ z ∂η, ∀ v, H < |r z v| →
      coefficient m (fun χ => g n (z, χ)) v = 0) :
    ∀ᵐ z ∂η, ∀ v, H < |r z v| → coefficient m (fun χ => k (z, χ)) v = 0 := by
  obtain ⟨ν, j, hc⟩ := exists_control u hg.term hb
  let ρ := (ν : Measure (Z × Phase Γ)) + η.prod m
  have hν : (ν : Measure (Z × Phase Γ)) ≤ ρ := Measure.le_add_right le_rfl
  have hη : η.prod m ≤ ρ := Measure.le_add_left le_rfl
  have hc' := hc.upgrade hν
  have he := hg.unique hc'.ac
  filter_upwards [Measure.ae_ae_of_ae_prod he, hc'.density_strip hη r hr hH hs]
    with z hz hstrip v hv
  refine (integral_congr_ae ?_).trans (hstrip v hv)
  filter_upwards [hz] with χ hχ
  rw [hχ]

variable [Fintype ι] {D : ℕ → Z × Phase Γ → Matrix ι ι ℂ}
  {J : Z × Phase Γ → Matrix ι ι ℂ}

theorem MatrixAC.strip (hJ : MatrixAC (η.prod m) u D J)
    (hi : ∀ i j n, Integrable (fun p => D n p i j) (η.prod m))
    {d : ℝ} (hb : ∀ i j n, (∫ p, ‖D n p i j‖ ∂η.prod m) ≤ d)
    (r : Z → Γ →+ ℝ) (hr : ∀ v, Continuous (fun z => r z v))
    {H : ℝ} (hH : 0 ≤ H) (hs : ∀ n, ∀ᵐ z ∂η, ∀ v,
      matrixCoeff m (fun χ => D n (z, χ)) v ≠ 0 → |r z v| ≤ H) :
    ∀ᵐ z ∂η, ∀ v, matrixCoeff m (fun χ => J (z, χ)) v ≠ 0 → |r z v| ≤ H := by
  have he (i j : ι) : ∀ᵐ z ∂η, ∀ v, H < |r z v| →
      coefficient m (fun χ => J (z, χ) i j) v = 0 := by
    apply (hJ i j).strip (cAvg_integral_le (hi i j) (hb i j)) r hr hH
    intro n
    filter_upwards [ae_all_iff.mpr hs, ae_all_iff.mpr fun t => (hi i j t).prod_right_ae]
      with z hz hin v hv
    have ht (t : ℕ) : (∫ χ, D t (z, χ) i j * wave (-v) χ ∂m) = 0 := by
      have h : matrixCoeff m (fun χ => D t (z, χ)) v = 0 := by
        by_contra h'
        exact hv.not_ge (hz t v h')
      exact congrArg (fun B => B i j) h
    unfold coefficient cAvg
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
    rw [integral_div, integral_finsetSum _ (fun t _ =>
      Boundary.integrable_test (hin t) (wave (-v)))]
    simp only [ht, Finset.sum_const_zero, zero_div]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with z hz v hn
  exact le_of_not_gt fun h => hn (Matrix.ext fun i j => hz i j v h)

end IET.Mass
end
