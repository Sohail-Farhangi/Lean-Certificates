module

public import IET.MassAssemble
public import IET.MassTerminal

/-! # Pairing from one family of geometric presentations

Invertibility of the base map allows all terminal products to be
obtained from the source family, even when no measurable choice of
the presentations has been made.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary Filter MeasureTheory
open scoped Matrix ComplexOrder

variable {Γ ι : Type*} [AddCommGroup Γ] [Fintype ι] [DecidableEq ι]
  {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y]
  [TopologicalSpace X] [TopologicalSpace Y]
  [BorelSpace (X × Y)] [TopologicalSpace.MetrizableSpace (X × Y)] [CompactSpace (X × Y)]
  [Countable Γ] [DecidableEq Γ] [Nonempty ι]
  {m : Measure (Phase Γ)} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
  [MeasureTheory.IsSeparable m]
  {η : Measure (X × Y)} [IsProbabilityMeasure η]
  {R : X → X} {S : (X × Y) ≃ᵐ (X × Y)}
  {T : ((X × Y) × Phase Γ) ≃ₜ ((X × Y) × Phase Γ)}
  {A : (X × Y) × Phase Γ → Matrix ι ι ℂ}
  {F : ℕ → (X × Y) × Phase Γ → Matrix ι ι ℂ}
  {H : ℝ}

local instance : Countable (Multiplicative Γ) := Multiplicative.ofAdd.surjective.countable

/-- A single set of a.e. hierarchy, clock and adjoint data suffices. -/
theorem paired_density_of_roofs (α : Type*) [Fintype α] [DecidableEq α]
    (hS : MeasurePreserving S η η) (hR : Ergodic R η.fst)
    (hf : ∀ᵐ z ∂η, (S z).1 = R z.1)
    (hT : MeasurePreserving T (η.prod m) (η.prod m))
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (h0 : ∀ᵐ x ∂η.prod m, F 0 x = 1)
    (hF : ∀ n, ∀ᵐ x ∂η.prod m, F (n + 1) x = A (T^[n] x) * F n x)
    (hm : ∀ n i j, Measurable (fun x => F n x i j))
    (r : X × Y → Γ →+ ℝ) (hr : ∀ v, Continuous (fun z => r z v))
    (hH : 0 ≤ H)
    (hP : ∀ᵐ z ∂η, ∃ P : Presentation α r S T F z, P.Roofs H)
    (hAdj : ∀ᵐ x ∂η.fst, Nonempty
      (AdjointData ((η.condKernel x).prod m) (fun n => slice (F n) x))) :
    ∃ (G : (X × Y) × Phase Γ → Matrix ι ι ℂ) (c : X × Y → ℂ),
      (∀ i j, Integrable (fun x => G x i j) (η.prod m)) ∧
      0 < η.prod m {x | G x ≠ 0} ∧
      (∀ᵐ x ∂η.prod m, (G x).PosSemidef) ∧
      (∀ᵐ x ∂η.prod m, ∀ n : ℕ, G (T^[n] x) = F n x * G x * (F n x)ᴴ) ∧
      (∀ᵐ z ∂η, ∀ t, matrixCoeff m (fun χ => G (z, χ)) t ≠ 0 → |r z t| ≤ H) ∧
      Measurable c ∧ c =ᵐ[η] fibreMass m (fun p => (G p).trace) ∧
      (∀ᵐ z ∂η, c (S z) = c z) ∧
      (∀ᵐ x ∂η.fst, 0 < η.condKernel x {y | 0 < (c (x, y)).re}) ∧
      ∀ᵐ z ∂η, 0 < (c z).re → ∀ P : Presentation α r S T F z, P.Paired m G (c z) := by
  exact paired_density α hS hR hf hT hA h0 hF hm r hr hH
    (hP.mono fun _ h => ⟨h.choose⟩)
    (terminal_ae α hS T.symm T.symm_apply_apply hP) hAdj

end IET.Mass
end
