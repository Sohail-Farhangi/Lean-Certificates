module

public import PMix.FaultMeas
public import Mathlib.MeasureTheory.Measure.Real

/-! # Summing the pulse estimate over a grid -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window MeasureTheory Filter Finset Real
open scoped Classical
namespace PMix.Cascade

variable {k : ℕ} {H : ℕ → Row k} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {η ρ β c C : ℝ} {p N m : ℕ}

/-- Uniform window estimate. R includes the fixed pulse constant
and the square of the maximum normalized row norm on a cell. -/
def GridEstimate (ν : Measure ℝ) (H : ℕ → Row k) (p : ℕ) (τ β c C : ℝ) :=
    ∀ s ≥ p, ∃ (n : ℕ) (I : Fin n → Set ℝ) (R : Fin n → ℝ),
      (∀ᵐ x ∂ν, ∃ i, x ∈ I i) ∧
      (∀ i, MeasurableSet (I i)) ∧
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, scale H (x-y) s < β) ∧
      (∑ i, R i) ≤ C ∧
      ∀ i, ∀ j ≥ s, ∀ d : ℝ, ∀ E ⊆ I i, MeasurableSet E →
        (∀ x ∈ E, ∀ y ∈ E, scale H (x-y) j < β) →
        (∀ x ∈ E, d ≤ weight (fault H τ x) s j) →
        ν.real E ≤ exp (-c*d) * R i

theorem GridEstimate.small (g : GridEstimate ν H p η β c C) {s j : ℕ} {d : ℝ} {E : Set ℝ}
    (hs : p ≤ s) (hj : s ≤ j) (hm : MeasurableSet E)
    (hpair : ∀ x ∈ E, ∀ y ∈ E, scale H (x-y) s < β → scale H (x-y) j < β)
    (hh : ∀ x ∈ E, d ≤ weight (fault H η x) s j) :
    ν.real E ≤ exp (-c*d)*C := by
  obtain ⟨n,I,R,hI,hmI,hdiam,hsum,hlocal⟩ := g s hs
  let S := fun i ↦ E ∩ I i
  have hsub : E ≤ᵐ[ν] ⋃ i ∈ univ, S i := by
    filter_upwards [hI] with x hx
    obtain ⟨i,hi⟩ := hx
    exact fun he ↦ Set.mem_iUnion₂.mpr ⟨i,mem_univ _,he,hi⟩
  apply (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hsub)).trans
  apply (measureReal_biUnion_finset_le univ S).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (exp_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ hlocal i j hj d _ Set.inter_subset_right
    (hm.inter (hmI i)) (fun x hx y hy ↦ hpair x hx.1 y hy.1 (hdiam i x hx.2 y hy.2))
    (fun x hx ↦ hh x hx.1)

theorem GridEstimate.slices (g : GridEstimate ν H p (η/2/2) β c C)
    (hp : Pinched H η ρ β) :
    ∀ᶠ m : ℕ in atTop, ∀ N ≥ p+m, ∀ u : ℝ,
      ν.real {x | Slice H η ρ N m x u} ≤ exp (-(c*ρ/4)*m)*C := by
  filter_upwards [hp] with m hm
  intro N hN u
  rw [show -(c*ρ/4)*m = -c*(ρ*m/4) by ring]
  refine g.small (s:=N-m) (j:=N-m/2) (by omega) (by omega)
    (measurable_slice measurable_id measurable_const _ _ _ _ _) ?_ (fun _ hx ↦ hx.2)
  intro x hx y hy
  have he := hm N (by omega) _ _ hx.1 hy.1
  rwa [sub_sub_sub_cancel_right] at he

end PMix.Cascade
