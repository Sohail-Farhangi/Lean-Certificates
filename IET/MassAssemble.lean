module

public import IET.MassPresentation
public import IET.MassSection
public import IET.MassJoint

/-! # Pairing the two orders of prefix multiplication

The main result is paired_density. The base X consists of states and Y
of twists. The input to the first-moment argument is on the *joint*
phase space over a state. The input to Haar orthogonality, covariance
and the strip arguments is on the conditional torus over a state and
twist. The two kinds of fibres are not identified.

We use a compact metrizable model of the skew product, with continuous
clock coordinates and one-step matrix entries. Constructing this model
and the geometric presentations from interval-exchange charts is a
separate task.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy IET.Prefix Filter MeasureTheory Set
open scoped Topology Matrix ComplexOrder

section PresentationDef

variable {Z Γ α ι : Type*} [AddCommGroup Γ] [Fintype ι] [DecidableEq ι]
  {r : Z → Γ →+ ℝ} {z : Z} {S : Z → Z} {T : Z × Phase Γ → Z × Phase Γ}
  {F : ℕ → Z × Phase Γ → Matrix ι ι ℂ}

/-- Coefficient pairing in the ungauged coordinates, with one scalar
normalizer for the whole fibre. -/
def Presentation.Paired [Fintype α] [DecidableEq α] [DecidableEq Γ]
    (P : Presentation α r S T F z) (m : Measure (Phase Γ))
    (G : Z × Phase Γ → Matrix ι ι ℂ) (c : ℂ) : Prop :=
  ∀ v, (∑ᶠ a, twist P.θ a * (forwardLimit P.g P.f P.p a *
    matrixCoeff m (fun χ => c⁻¹ • ungauge (P.p 0) (G (z, χ))) (v - P.π a)).trace) =
      if v = 0 then 1 else 0

end PresentationDef

variable {Γ ι : Type*} [AddCommGroup Γ] [Fintype ι] [DecidableEq ι]
  {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y]
  [TopologicalSpace X] [TopologicalSpace Y]
  [BorelSpace (X × Y)] [TopologicalSpace.MetrizableSpace (X × Y)] [CompactSpace (X × Y)]
  [Countable Γ] [DecidableEq Γ] [Nonempty ι]
  {m : Measure (Phase Γ)} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
  [MeasureTheory.IsSeparable m]
  {η : Measure (X × Y)} [IsProbabilityMeasure η]
  {R : X → X} {S : X × Y → X × Y}
  {T : ((X × Y) × Phase Γ) ≃ₜ ((X × Y) × Phase Γ)}
  {A : (X × Y) × Phase Γ → Matrix ι ι ℂ}
  {F : ℕ → (X × Y) × Phase Γ → Matrix ι ι ℂ}
  {H : ℝ}

local instance : Countable (Multiplicative Γ) := Multiplicative.ofAdd.surjective.countable

/-- Construction, covariance, strip and normalization of the backward
density, and the delta identity for the pairing with the forward limit. -/
theorem paired_density (α : Type*) [Fintype α] [DecidableEq α]
    (hS : MeasurePreserving S η η) (hR : Ergodic R η.fst)
    (hf : ∀ᵐ z ∂η, (S z).1 = R z.1)
    (hT : MeasurePreserving T (η.prod m) (η.prod m))
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (h0 : ∀ᵐ x ∂η.prod m, F 0 x = 1)
    (hF : ∀ n, ∀ᵐ x ∂η.prod m, F (n + 1) x = A (T^[n] x) * F n x)
    (hm : ∀ n i j, Measurable (fun x => F n x i j))
    (r : X × Y → Γ →+ ℝ) (hr : ∀ v, Continuous (fun z => r z v))
    (hH : 0 ≤ H)
    (hP : ∀ᵐ z ∂η, Nonempty (Presentation α r S T F z))
    (hterminal : ∀ n, ∀ᵐ z ∂η,
      Nonempty (TerminalProduct (α → ℤ) (r z) H (fun χ => F n (T.symm^[n] (z, χ)))))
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
  have hstart (n : ℕ) : ∀ᵐ z ∂η, Nonempty
      (InitialProduct (α → ℤ) (r z) (fun χ => F n (z, χ))) :=
    hP.mono fun _ h => ⟨h.some.initial n⟩
  have h₂ (n : ℕ) : ∀ᵐ z ∂η, (∫ χ, frob (F n (z, χ)) ^ 2 ∂m) = Fintype.card ι :=
    hP.mono fun _ h => (h.some.initial n).mass h.some.injective
  have hi := (product_upper (show 0 < (Fintype.card ι : ℝ) by positivity)
    (fun n => frob_measurable (hm n)) h₂).1
  have hl := joint_lower hm hi hAdj
  obtain ⟨G, hG, hpos, hps, hc, hs⟩ :=
    covariant_strip (α → ℤ) hT hA h0 hF hm r hr
      (hP.mono fun _ h => h.some.injective) hH hstart hterminal hl
  have he : ∀ᵐ z ∂η, ∀ n i j, Integrable (fun χ => G (S^[n] z, χ) i j) m := by
    simp only [ae_all_iff]
    exact fun n i j => (hS.iterate n).quasiMeasurePreserving.ae (hG i j).prod_right_ae
  have hcov := Measure.ae_ae_of_ae_prod hc
  have ho : ∀ᵐ z ∂η, Nonempty (AtOrbit α ι m S r H (fun p => (G p).trace) z) := by
    filter_upwards [hP, he, hs, hcov] with z hz hi' hs' hc'
    exact ⟨hz.some.orbit hi' hs' hc'⟩
  obtain ⟨c, hm', hc', hinv, hmass, hd⟩ := normalized_delta α hS hR hf hG hps hpos r
    (Measurable.of_eval fun v => (hr v).measurable) ho
  refine ⟨G, c, hG, hpos, hps, hc, hs, hm', hc', hinv, hmass, ?_⟩
  filter_upwards [he, hs, hcov, hd] with z hi' hs' hcov' hd' hz P
  exact hd' hz (P.orbit hi' hs' hcov')

end IET.Mass
end
