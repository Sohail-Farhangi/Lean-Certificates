module

public import IET.LocalCell

/-! # The measurable-coordinate version of the strip and covariance argument -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary Filter MeasureTheory Set
open scoped Topology Matrix ComplexOrder

variable {Z Γ ι β : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
  [AddCommGroup Γ] [Countable Γ] [Fintype ι]
  {η : Measure Z} {m : Measure (Phase Γ)} [IsFiniteMeasure η] [IsProbabilityMeasure m]
  {d H : ℝ} {u : Ultrafilter ℕ}

local instance : Countable (Multiplicative Γ) := Multiplicative.ofAdd.surjective.countable

structure Cells (β : Type*) (r : Z → Γ →+ ℝ) (S : Z ≃ᵐ Z)
    (T : (Z × Phase Γ) ≃ᵐ (Z × Phase Γ)) (A : Z × Phase Γ → Matrix ι ι ℂ) where
  s : β → Set Z
  meas : ∀ a, MeasurableSet (s a)
  cover : ∀ z, ∃ a, z ∈ s a
  base : ∀ p, (T p).1 = S p.1
  inverse : ∀ a, ∃ U, Continuous U ∧ ∀ p, S.symm p.1 ∈ s a → T.symm p = U p
  matrix : ∀ a, ∃ B : Z × Phase Γ → Matrix ι ι ℂ, (∀ i j, Continuous (fun p => B p i j)) ∧
    ∀ p, p.1 ∈ s a → A p = B p
  clock : ∀ a, ∃ b : Z → Γ →+ ℝ, (∀ v, Continuous (fun z => b z v)) ∧
    ∀ z ∈ s a, r z = b z

variable [BorelSpace Z] [TopologicalSpace.MetrizableSpace Z] [CompactSpace Z] [Countable β]
  {D : ℕ → Z × Phase Γ → Matrix ι ι ℂ} {J A : Z × Phase Γ → Matrix ι ι ℂ}
  {S : Z ≃ᵐ Z} {T : (Z × Phase Γ) ≃ᵐ (Z × Phase Γ)} {r : Z → Γ →+ ℝ}

theorem Cells.covariance (c : Cells β r S T A) (hJ : MatrixAC (η.prod m) u D J)
    (hl : (u : Filter ℕ) ≤ atTop) (ht : MeasurePreserving T (η.prod m) (η.prod m))
    (hi : ∀ i j n, Integrable (fun p => D n p i j) (η.prod m))
    (hb : ∀ i j n, ∀ᵐ z ∂η, (∫ x, ‖D n (z,x) i j‖ ∂m) ≤ d)
    (hc : ∀ n, ∀ᵐ p ∂η.prod m, D (n+1) (T p) = A p * D n p * (A p)ᴴ) :
    ∀ᵐ p ∂η.prod m, J (T p) = A p * J p * (A p)ᴴ := by
  have h (a : β) : ∀ᵐ p ∂η.prod m, p.1 ∈ c.s a → J (T p) = A p * J p * (A p)ᴴ := by
    obtain ⟨U,hu,he⟩ := c.inverse a
    obtain ⟨B,ha,he'⟩ := c.matrix a
    exact hJ.local_covariance hl ht hi hb hc (c.meas a) (S.symm.measurable (c.meas a))
      (fun p => by simp [c.base]) hu he ha he'
  filter_upwards [ae_all_iff.mpr h] with p hp
  obtain ⟨a,ha⟩ := c.cover p.1
  exact hp a ha

theorem Cells.strip [m.IsMulLeftInvariant] (c : Cells β r S T A)
    (hJ : MatrixAC (η.prod m) u D J)
    (hi : ∀ i j n, Integrable (fun p => D n p i j) (η.prod m))
    (hb : ∀ i j n, ∀ᵐ z ∂η, (∫ x, ‖D n (z,x) i j‖ ∂m) ≤ d)
    (hH : 0 ≤ H) (hs : ∀ n, ∀ᵐ z ∂η, ∀ t,
      matrixCoeff m (fun χ => D n (z,χ)) t ≠ 0 → |r z t| ≤ H) :
    ∀ᵐ z ∂η, ∀ t, matrixCoeff m (fun χ => J (z,χ)) t ≠ 0 → |r z t| ≤ H := by
  have h (a : β) : ∀ᵐ z ∂η, z ∈ c.s a → ∀ t,
      matrixCoeff m (fun χ => J (z,χ)) t ≠ 0 → |r z t| ≤ H := by
    obtain ⟨b,hb',he⟩ := c.clock a
    have ee (F : Z × Phase Γ → Matrix ι ι ℂ) (p : Z × Phase Γ) (i j : ι) :
        restrictMatrix (c.s a) F p i j = mask (c.s a) (fun q => F q i j) p :=
      (mask_apply (c.s a) (fun q => F q i j) p).symm
    have hi' (i j : ι) (n : ℕ) :
        Integrable (fun p => restrictMatrix (c.s a) (D n) p i j) (η.prod m) := by
      simp_rw [ee]
      exact (hi i j n).indicator (measurable_fst (c.meas a))
    have hu' (i j : ι) (n : ℕ) :
        (∫ p, ‖restrictMatrix (c.s a) (D n) p i j‖ ∂η.prod m) ≤ ∫ _ : Z, d ∂η := by
      simp_rw [ee]
      exact masked_bound (c.meas a) (hi i j n) (hb i j n)
    have hs' (n : ℕ) : ∀ᵐ z ∂η, ∀ t,
        matrixCoeff m (fun χ => restrictMatrix (c.s a) (D n) (z,χ)) t ≠ 0 → |b z t| ≤ H := by
      filter_upwards [hs n] with z hz t ht
      by_cases hm : z ∈ c.s a
      · rw [← he z hm]
        exact hz t (by simpa [restrictMatrix,hm] using ht)
      apply False.elim
      apply ht
      ext i j
      simp [restrictMatrix, hm, matrixCoeff, coefficient]
    filter_upwards [(hJ.mask hi hb (c.meas a)).strip hi' hu' b hb' hH hs'] with z hz hm
    rw [he z hm]
    simpa [restrictMatrix,hm] using hz
  filter_upwards [ae_all_iff.mpr h] with z hz
  obtain ⟨a,ha⟩ := c.cover z
  exact hz a ha

end IET.Mass
end
