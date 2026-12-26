module

public import IET.LocalMaskTransport

/-! # Covariance and strips on countably many coordinate cells -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction Matrix ComplexConjugate

variable {Z X ι : Type*} [MeasurableSpace Z] [MeasurableSpace X] [Fintype ι]
  {η : Measure Z} {m : Measure X} [IsFiniteMeasure η] [IsFiniteMeasure m]
  {d : ℝ} {g : ℕ → Z × X → ℂ}

theorem cAvg_bound_fibre (hi : ∀ n, Integrable (g n) (η.prod m))
    (hb : ∀ n, ∀ᵐ z ∂η, (∫ x, ‖g n (z,x)‖ ∂m) ≤ d)
    (n : ℕ) : ∀ᵐ z ∂η, (∫ x, ‖cAvg g n (z,x)‖ ∂m) ≤ d := by
  filter_upwards [ae_all_iff.mpr fun k => (hi k).prod_right_ae, ae_all_iff.mpr hb] with z hz hb'
  exact cAvg_integral_le (g := fun k x => g k (z,x)) hz hb' n

variable [TopologicalSpace Z] [TopologicalSpace X] [BorelSpace Z] [BorelSpace (Z × X)]
  [TopologicalSpace.MetrizableSpace Z] [TopologicalSpace.MetrizableSpace (Z × X)]
  [CompactSpace (Z × X)] {u : Ultrafilter ℕ}
  {D : ℕ → Z × X → Matrix ι ι ℂ} {J A B : Z × X → Matrix ι ι ℂ}
  {T : (Z × X) ≃ᵐ (Z × X)} {U : Z × X → Z × X}

def restrictMatrix (s : Set Z) (F : Z × X → Matrix ι ι ℂ) (p : Z × X) : Matrix ι ι ℂ :=
  s.indicator (fun _ => (1:ℂ)) p.1 • F p

omit [Fintype ι] in
theorem MatrixAC.mask (hJ : MatrixAC (η.prod m) u D J)
    (hi : ∀ i j n, Integrable (fun p => D n p i j) (η.prod m))
    (hb : ∀ i j n, ∀ᵐ z ∂η, (∫ x, ‖D n (z,x) i j‖ ∂m) ≤ d)
    {s : Set Z} (hs : MeasurableSet s) :
    MatrixAC (η.prod m) u (fun n => restrictMatrix s (D n)) (restrictMatrix s J) := by
  intro i j
  apply ((hJ i j).mask (cAvg_bound_fibre (hi i j) (hb i j)) hs).congr
  · intro n
    exact .of_forall fun p => by
      rw [mask_apply]
      exact (cAvg_mul (fun t : Z × X => s.indicator (fun _ => (1:ℂ)) t.1)
        (fun k t => D k t i j) n p).symm
  exact .of_forall fun p => mask_apply s _ p

theorem MatrixAC.local_covariance (hJ : MatrixAC (η.prod m) u D J)
    (hl : (u : Filter ℕ) ≤ atTop) (ht : MeasurePreserving T (η.prod m) (η.prod m))
    (hi : ∀ i j n, Integrable (fun p => D n p i j) (η.prod m))
    (hb : ∀ i j n, ∀ᵐ z ∂η, (∫ x, ‖D n (z,x) i j‖ ∂m) ≤ d)
    (hc : ∀ n, ∀ᵐ p ∂η.prod m, D (n+1) (T p) = A p * D n p * (A p)ᴴ)
    {s t : Set Z} (hs : MeasurableSet s) (ht' : MeasurableSet t)
    (he : ∀ p, (T p).1 ∈ t ↔ p.1 ∈ s)
    (hu : Continuous U) (hu' : ∀ p, p.1 ∈ t → T.symm p = U p)
    (ha : ∀ i j, Continuous (fun p => B p i j)) (ha' : ∀ p, p.1 ∈ s → A p = B p) :
    ∀ᵐ p ∂η.prod m, p.1 ∈ s → J (T p) = A p * J p * (A p)ᴴ := by
  have hupp (i j : ι) (n : ℕ) : (∫ p, ‖D n p i j‖ ∂η.prod m) ≤ ∫ _ : Z, d ∂η := by
    rw [integral_prod _ (hi i j n).norm]
    exact integral_mono_ae (hi i j n).norm.integral_prod_left (integrable_const _) (hb i j n)
  have heq (i j : ι) :
      (fun p => Mass.mask t (fun q => J q i j) (T p)) =ᵐ[η.prod m]
        (fun p => (B p * restrictMatrix s J p * (B p)ᴴ) i j) := by
    have h₁ := ((hJ i j).shift hl (hi i j) (hupp i j)).mask_comp
      (cAvg_bound_fibre (fun n => hi i j (n+1)) (fun n => hb i j (n+1))) ht' ht hu hu'
    have h₂ := (hJ.mask hi hb hs).conjugate ha i j
    apply AC.unique (h₁.congr _ .rfl) h₂
    intro n
    filter_upwards [ae_all_iff.mpr hc] with p hp
    by_cases hz : p.1 ∈ s
    · simp [Mass.mask, (he p).mpr hz, cAvg, hp, ha' p hz, restrictMatrix, hz]
    simp [Mass.mask, mt (he p).mp hz, cAvg, restrictMatrix, hz]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (heq i)] with p hp hz
  apply Matrix.ext
  intro i j
  simpa [Mass.mask, (he p).mpr hz, ha' p hz, restrictMatrix, hz] using hp i j

end IET.Mass
end
