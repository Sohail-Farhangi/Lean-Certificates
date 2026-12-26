module

public import IET.LocalMask

/-! # Transport under measurable skew maps with continuous local models -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [TopologicalSpace Z] [TopologicalSpace X] [BorelSpace Z] [BorelSpace (Z × X)]
  [TopologicalSpace.MetrizableSpace Z] {η : Measure Z} {m : Measure X}
  {ρ : Measure (Z × X)} [IsFiniteMeasure η] [IsFiniteMeasure m]
  {l : Filter ℕ} {g : ℕ → Z × X → ℂ} {j : Z × X → ℂ} {d : ℝ}
  {T : (Z × X) ≃ᵐ (Z × X)} {U : Z × X → Z × X}

theorem Control.mask_comp (hc : Control (η.prod m) l g ρ j)
    (hb : ∀ n, ∀ᵐ z ∂η, (∫ x, ‖g n (z,x)‖ ∂m) ≤ d)
    {s : Set Z} (hs : MeasurableSet s)
    (ht : MeasurePreserving T (η.prod m) (η.prod m))
    (hu : Continuous U) (he : ∀ p, p.1 ∈ s → T.symm p = U p) :
    Control (η.prod m) l (fun n p => Mass.mask s (g n) (T p)) (ρ.map T.symm)
      (fun p => Mass.mask s j (T p)) := by
  have h := hc.mask hb hs
  let W := fun p => Mass.mask s j (T p)
  have hw : Integrable W (ρ.map T.symm) := by
    rw [T.symm.measurableEmbedding.integrable_map_iff]
    simpa [W, Function.comp_def] using h.density
  refine ⟨fun n => ht.integrable_comp_of_integrable (h.term n), hw, fun φ => ?_⟩
  let ψ := φ.compContinuous ⟨U,hu⟩
  have hk (f : Z × X → ℂ) (p : Z × X) :
      φ (T.symm p) * Mass.mask s f p = ψ p * Mass.mask s f p := by
    by_cases hm : p.1 ∈ s
    · rw [he p hm]
      rfl
    simp [Mass.mask, hm]
  have hterm (n : ℕ) : (∫ p, φ p * Mass.mask s (g n) (T p) ∂η.prod m) =
      ∫ p, ψ p * Mass.mask s (g n) p ∂η.prod m := by
    rw [← ht.integral_comp T.measurableEmbedding (fun p => ψ p * Mass.mask s (g n) p)]
    exact integral_congr_ae <| .of_forall fun p => by simpa using hk (g n) (T p)
  simp_rw [hterm]
  rw [integral_map_equiv]
  simpa only [T.apply_symm_apply,hk] using h.tendsto ψ

variable [TopologicalSpace.MetrizableSpace (Z × X)] [CompactSpace (Z × X)] {u : Ultrafilter ℕ}

theorem AC.mask_comp (hc : AC (η.prod m) u g j)
    (hb : ∀ n, ∀ᵐ z ∂η, (∫ x, ‖g n (z,x)‖ ∂m) ≤ d)
    {s : Set Z} (hs : MeasurableSet s)
    (ht : MeasurePreserving T (η.prod m) (η.prod m))
    (hu : Continuous U) (he : ∀ p, p.1 ∈ s → T.symm p = U p) :
    AC (η.prod m) u (fun n p => Mass.mask s (g n) (T p))
      (fun p => Mass.mask s j (T p)) := by
  have h' (n : ℕ) : (∫ p, ‖g n p‖ ∂η.prod m) ≤ ∫ _ : Z, d ∂η := by
    rw [integral_prod _ (hc.term n).norm]
    exact integral_mono_ae (hc.term n).norm.integral_prod_left (integrable_const _) (hb n)
  obtain ⟨ν,k,hk⟩ := exists_control u hc.term h'
  have hne := hk.ac.unique hc
  have ht' : MeasurePreserving T.symm (η.prod m) (η.prod m) := MeasurePreserving.symm T ht
  have hrn := T.symm.measurableEmbedding.rnDeriv_map (ν : Measure (Z × X)) (η.prod m)
  rw [ht'.map_eq] at hrn
  apply (hk.mask_comp hb hs ht hu he).ac.congr (fun _ => .rfl)
  filter_upwards [ht.quasiMeasurePreserving.ae hrn, ht.quasiMeasurePreserving.ae hne]
    with p hp hq
  simp only [T.symm_apply_apply] at hp
  by_cases h : (T p).1 ∈ s
  · simpa [acPart, hp, Mass.mask, h] using hq
  simp [acPart,Mass.mask,h]

theorem AC.mask (hc : AC (η.prod m) u g j)
    (hb : ∀ n, ∀ᵐ z ∂η, (∫ x, ‖g n (z,x)‖ ∂m) ≤ d)
    {s : Set Z} (hs : MeasurableSet s) :
    AC (η.prod m) u (fun n => Mass.mask s (g n))
      (Mass.mask s j) :=
  hc.mask_comp (T := MeasurableEquiv.refl _) hb hs (MeasurePreserving.id _) continuous_id
    (fun _ _ => rfl)

omit [TopologicalSpace Z] [TopologicalSpace X] [BorelSpace Z] [BorelSpace (Z × X)]
  [TopologicalSpace.MetrizableSpace Z] [TopologicalSpace.MetrizableSpace (Z × X)]
  [CompactSpace (Z × X)] in
theorem masked_bound {s : Set Z} (hs : MeasurableSet s)
    (hc : Integrable j (η.prod m)) (hb : ∀ᵐ z ∂η, (∫ x, ‖j (z,x)‖ ∂m) ≤ d) :
    (∫ p, ‖Mass.mask s j p‖ ∂η.prod m) ≤ ∫ _ : Z, d ∂η := by
  have hi : Integrable (Mass.mask s j) (η.prod m) := hc.indicator (measurable_fst hs)
  rw [integral_prod _ hi.norm]
  apply integral_mono_ae hi.norm.integral_prod_left (integrable_const _)
  filter_upwards [hb] with z hz
  by_cases h : z ∈ s
  · simpa [Mass.mask, h] using hz
  simpa [Mass.mask,h] using (integral_nonneg fun x => norm_nonneg _).trans hz

end IET.Mass
end
