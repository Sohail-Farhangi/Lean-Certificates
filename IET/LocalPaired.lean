module

public import IET.LocalDensity

/-! # The pairing theorem with measurable time-lattice frames -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary Filter MeasureTheory Set
open scoped Matrix ComplexOrder

theorem measurable_of_cells {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable γ]
    {s : γ → Set α} (hm : ∀ a, MeasurableSet (s a)) (hs : ∀ x, ∃ a, x ∈ s a)
    {f : α → β} (h : ∀ a, ∃ g, Measurable g ∧ ∀ x ∈ s a, f x = g x) :
    Measurable f := by
  choose g hg he using h
  intro U hu
  have hh : f ⁻¹' U = ⋃ a, s a ∩ (g a ⁻¹' U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha⟩ := hs x
      exact mem_iUnion.mpr ⟨a,ha,show g a x ∈ U from (he a x ha) ▸ (show f x ∈ U from hx)⟩
    intro hx
    obtain ⟨a,ha,hx'⟩ := mem_iUnion.mp hx
    change f x ∈ U
    rw [he a x ha]
    exact hx'
  rw [hh]
  exact MeasurableSet.iUnion fun a => (hm a).inter (hg a hu)

variable {β : Type*} [Countable β] {Γ ι : Type*} [AddCommGroup Γ] [Fintype ι] [DecidableEq ι]
  {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y]
  [TopologicalSpace X] [TopologicalSpace Y]
  [BorelSpace (X × Y)] [TopologicalSpace.MetrizableSpace (X × Y)] [CompactSpace (X × Y)]
  [Countable Γ] [DecidableEq Γ] [Nonempty ι]
  {m : Measure (Phase Γ)} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
  [MeasureTheory.IsSeparable m]
  {η : Measure (X × Y)} [IsProbabilityMeasure η]
  {R : X → X} {S : (X × Y) ≃ᵐ (X × Y)}
  {T : ((X × Y) × Phase Γ) ≃ᵐ ((X × Y) × Phase Γ)}
  {A : (X × Y) × Phase Γ → Matrix ι ι ℂ}
  {F : ℕ → (X × Y) × Phase Γ → Matrix ι ι ℂ}
  {H : ℝ}

local instance : Countable (Multiplicative Γ) := Multiplicative.ofAdd.surjective.countable

/-- A single set of a.e. hierarchy, clock and adjoint data suffices. -/
theorem Cells.paired (α : Type*) [Fintype α] [DecidableEq α]
    (hS : MeasurePreserving S η η) (hR : Ergodic R η.fst)
    (hf : ∀ᵐ z ∂η, (S z).1 = R z.1)
    (hT : MeasurePreserving T (η.prod m) (η.prod m))
    (h0 : ∀ᵐ x ∂η.prod m, F 0 x = 1)
    (hF : ∀ n, ∀ᵐ x ∂η.prod m, F (n + 1) x = A (T^[n] x) * F n x)
    (hm : ∀ n i j, Measurable (fun x => F n x i j))
    (r : X × Y → Γ →+ ℝ) (hcells : Cells β r S T A)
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
  have hP' := hP
  have hP : ∀ᵐ z ∂η, Nonempty (Presentation α r S T F z) := hP.mono fun _ h => ⟨h.choose⟩
  have hr (v : Γ) : Measurable (fun z => r z v) := by
    apply measurable_of_cells hcells.meas hcells.cover
    intro a
    obtain ⟨b,hb,he⟩ := hcells.clock a
    exact ⟨_, (hb v).measurable, fun z hz => by rw [he z hz]⟩
  have h₂ (n : ℕ) : ∀ᵐ z ∂η, (∫ χ, frob (F n (z, χ)) ^ 2 ∂m) = Fintype.card ι :=
    hP.mono fun _ h => (h.some.initial n).mass h.some.injective
  have hi := (product_upper (show 0 < (Fintype.card ι : ℝ) by positivity)
    (fun n => frob_measurable (hm n)) h₂).1
  obtain ⟨a,ha,hl⟩ := joint_lower hm hi hAdj
  obtain ⟨G, hG, hpos, hps, hc, hs⟩ :=
    hcells.density α hS hT h0 hF hm hH hP' ha hl
  have he : ∀ᵐ z ∂η, ∀ n i j, Integrable (fun χ => G (S^[n] z, χ) i j) m := by
    simp only [ae_all_iff]
    exact fun n i j => (hS.iterate n).quasiMeasurePreserving.ae (hG i j).prod_right_ae
  have hcov := Measure.ae_ae_of_ae_prod hc
  have ho : ∀ᵐ z ∂η, Nonempty (AtOrbit α ι m S r H (fun p => (G p).trace) z) := by
    filter_upwards [hP, he, hs, hcov] with z hz hi' hs' hc'
    exact ⟨hz.some.orbit hi' hs' hc'⟩
  obtain ⟨c, hm', hc', hinv, hmass, hd⟩ := normalized_delta α hS hR hf hG hps hpos r
    (Measurable.of_eval hr) ho
  refine ⟨G, c, hG, hpos, hps, hc, hs, hm', hc', hinv, hmass, ?_⟩
  filter_upwards [he, hs, hcov, hd] with z hi' hs' hcov' hd' hz P
  exact hd' hz (P.orbit hi' hs' hcov')

end IET.Mass
end
