module

public import IET.LocalFloors

/-!
# From partial towers to the phase mass bound

This is the direct interface between the geometric chart, the spectral
clock and the first-moment estimate. The same vector k is used at all
future depths.
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory Set IET.Boundary IET.Clock IET.Hierarchy IET.Prefix Mixing
open scoped InnerProductSpace Topology ComplexConjugate

variable {X Y G Δ ι : Type*} [AddCommGroup G] [AddCommGroup Δ]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ω : Measure Y}
  {T : X → X} {S : Y → Y} {ν : Measure (Phase Δ)}
  {B : ι → Set Y} {u : ℕ → Tower μ ω}

def Charts.subseq [MetricSpace Y] {k : ℕ → ι → ℤ} (c : Charts T S ω B u k)
    {α : ℕ → ℕ} (ha : StrictMono α) : Charts T S ω B (u ∘ α) (k ∘ α) where
  R := c.R ∘ α
  A := c.A ∘ α
  meas n := c.meas (α n)
  pres n := c.pres (α n)
  lim := c.lim.mono fun _ h => h.comp ha.tendsto_atTop
  cuts i := (c.cuts i).mono fun _ h => ha.tendsto_atTop.eventually h
  returns i := ha.tendsto_atTop.eventually (c.returns i)

def Witness.subseq [MetricSpace X] {D : Set Y} (v : Witness T u D)
    {α : ℕ → ℕ} (ha : StrictMono α) : Witness T (u ∘ α) D where
  ref n := v.ref (α n)
  z n := v.z (α n)
  c := v.c
  pos := v.pos
  mass := v.mass
  cuts := v.cuts.mono fun _ h => ha.tendsto_atTop.eventually h
  advance n := v.advance (α n)
  height n := v.height (α n)
  shrink := v.shrink.comp ha.tendsto_atTop
  size := v.size.comp ha.tendsto_atTop
  close δ hδ := ha.tendsto_atTop.eventually (v.close δ hδ)

variable [DecidableEq ι]

theorem continuous_row (g : ι → Δ) (w : List ι) (b : Δ) (i : ι) :
    Continuous (fun χ => row g (twist χ) w b i) := by
  induction w generalizing b with
  | nil => simp [row, starts, continuous_const]
  | cons a w ih =>
    simp_rw [row_cons]
    apply Continuous.add _ (ih _)
    by_cases ha : a = i
    · simp only [ite_eq_left ha]
      exact (wave b).continuous
    · simp only [ite_eq_right ha]
      exact continuous_const

variable [Fintype ι] [IsFiniteMeasure ν]

theorem size_integrable (g : ι → Δ) (w : ι → List ι) (v z : ι → ℝ) (b : ℝ) :
    Integrable (fun χ => Mass.size (matrix g (twist χ) w) v z b) ν := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul ((continuous_row g (w j) 0 i).norm.pow 2)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ω] [Countable Δ]
  [MetricSpace X] [BorelSpace X] [WeaklyLocallyCompactSpace X] [μ.Regular]
  [MetricSpace Y] [BorelSpace Y] [WeaklyLocallyCompactSpace Y] [ω.Regular]
  {U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ} {f : Lp ℂ 2 μ}
  {word : ℕ → ι → List ι} {b : ℕ → ℝ}

/-- The adjoint relations and single family of preimages used by
the statewise mass estimate. -/
theorem adjoint_data (hT : MeasurePreserving T μ μ)
    (hU : U.toLinearIsometry = IET.pull hT) (hf : FullSupport T f)
    (hS : MeasurePreserving S ω ω) (hs : Function.Surjective (IET.pull hS))
    (hB : ∀ i, MeasurableSet (B i))
    (h : ℕ → G →+ ℤ) (π : G →+ Δ) (hp : Function.Surjective π)
    (hM : HasMoments (dualVectorSpectralMeasure (action U) f) h π ν)
    (g : ι → G) (chart : Charts T S ω B u (fun n i => h n (g i)))
    (i₀ : ι) (v : Witness T u (B i₀))
    (F : ∀ n, Floors ω S B (word n))
    (hb : ∀ n, 0 ≤ b n) (hm : ∀ n, b n * ∑ j, ω.real ((F n).level j 0) ≤ 1) :
    ∃ (C : ℝ) (k : ι → Lp ℂ 2 ν) (kn : ℕ → ι → Lp ℂ 2 ν), (∃ i, k i ≠ 0) ∧
      (∀ n, ∀ᵐ χ ∂ν, ∀ i, k i χ =
        ∑ j, conj (matrix (π ∘ g) (twist χ) (word n) j i) * kn n j χ) ∧
      (∀ n, b n * ∑ j, ‖kn n j‖ ^ 2 ≤ C) := by
  obtain ⟨L, hn, ht⟩ := tower_local_map hT hU hf hS hB h π hp hM g chart i₀ v
  refine ⟨‖L‖ ^ 2, ht.tower_data (fun i => flag ω (hB i))
    (fun n j => flag ω ((F n).meas j 0)) word (forward hS) b ⟨i₀, hn⟩
    (fun n j => (F n).reads hS hs hB j)
    (fun n i => (F n).marked_partition hS hB i) hb ?_⟩
  simpa only [flag_energy] using hm

/-- A uniform lower bound for the first moment at every future depth
of a state, deduced from towers and the limiting clock. -/
theorem phase_mass (hT : MeasurePreserving T μ μ)
    (hU : U.toLinearIsometry = IET.pull hT) (hf : FullSupport T f)
    (hS : MeasurePreserving S ω ω) (hs : Function.Surjective (IET.pull hS))
    (hB : ∀ i, MeasurableSet (B i))
    (h : ℕ → G →+ ℤ) (π : G →+ Δ) (hp : Function.Surjective π)
    (hM : HasMoments (dualVectorSpectralMeasure (action U) f) h π ν)
    (g : ι → G) (chart : Charts T S ω B u (fun n i => h n (g i)))
    (i₀ : ι) (v : Witness T u (B i₀))
    (F : ∀ n, Floors ω S B (word n))
    (hb : ∀ n, 0 < b n) (hm : ∀ n, b n * ∑ j, ω.real ((F n).level j 0) ≤ 1)
    {z : ι → ℝ} {w : ℕ → ι → ℝ} {δ : ℝ}
    (hz : ∀ i, 0 < z i) (hδ : 0 < δ) (hw : ∀ n i j, δ * z i ≤ w n j) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤
      ∫ χ, Mass.size (matrix (π ∘ g) (twist χ) (word n)) (w n) z (b n) ∂ν := by
  obtain ⟨C, k, kn, hk, he, hkn⟩ := adjoint_data hT hU hf hS hs hB h π hp hM g chart i₀ v F
    (fun n => (hb n).le) hm
  exact Mass.adjoint_lower (fun n χ => matrix (π ∘ g) (twist χ) (word n)) k kn hb hz hδ hw
    hk he hkn (fun n => size_integrable _ _ _ _ _)

end IET.Local

end
