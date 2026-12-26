module

public import IET.LocalFuture
public import IET.MassGlobal

/-!
# Statewise and global lower bounds for realizable exchange charts

The quantifier over phase laws is universal. This is important when
one needs a compatible conditional distribution at almost every state:
nothing here fixes a preferred subsequence.
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory IET.Compress IET.Boundary IET.Hierarchy IET.Prefix Mixing
open scoped InnerProductSpace Topology ComplexConjugate

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι]
  {L : Layout ι} {r : ι → ℝ} {f : Lp ℂ 2 uniform}
  {h : IntervalModel 0 1 uniform T}

def Approx.clock {ε : ℝ} (V : Approx T L r ε) : (ι → ℤ) →+ ℤ :=
  Clock.integers fun i => V.h i

/-- The conditional phase law is witnessed by actual first returns of
increasing accuracy. No choice of these witnesses has to be measurable. -/
def HasLaw (T : ℝ → ℝ) (L : Layout ι) (r : ι → ℝ)
    (σ : Measure Frequency) (ν : Measure (Phase (ι → ℤ))) : Prop :=
  ∃ (ε : ℕ → ℝ) (V : ∀ n, Approx T L r (ε n)), (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    Clock.HasMoments σ (fun n => (V n).clock) (AddMonoidHom.id _) ν

theorem HasLaw.track {σ : Measure Frequency} {ν : Measure (Phase (ι → ℤ))}
    (hm : HasLaw T L r σ ν) (hr : ∀ i, 0 < r i) :
    ∃ P : Track T L r, Clock.HasMoments σ P.clocks (AddMonoidHom.id _) ν := by
  obtain ⟨e,V,hp,he,hM⟩ := hm
  obtain ⟨N,c,hc,hfit⟩ := choose_tail he V hr
  exact ⟨⟨fun n => e (n+N), fun n => hp _, he.comp (tendsto_add_atTop_nat N),
    fun n => V (n+N), c, hc, hfit⟩,fun a => (hM a).comp (tendsto_add_atTop_nat N)⟩

theorem Realized.hasLaw (hl : Live h.preserves f) (hn : ‖f‖ = 1)
    (hv : Realized T L r) (hr : ∀ i, 0 < r i) :
    ∃ ν : ProbabilityMeasure (Phase (ι → ℤ)),
      HasLaw T L r (dualVectorSpectralMeasure (action h.unitary) f) ν := by
  let _ := Clock.vector_probability h.unitary f hn
  obtain ⟨P⟩ := hv.track hr
  have hs := Clock.vector_rajchman h.unitary f (by rw [h.unitary_eq]; exact hl.decay)
  obtain ⟨α,hα,_,ν,hν,hM⟩ := Clock.extract_law hs P.clocks
  have ht := Clock.weak_convergence _ hM
  exact ⟨_,P.ε ∘ α,fun n => P.V (α n), fun n => P.pos _, P.shrink.comp hα.tendsto_atTop,
    Local.moments_of_weak_law ht⟩

variable [DecidableEq ι] {ν : Measure (Phase (ι → ℤ))} [IsFiniteMeasure ν]

/-- The exact phase preimages from a live vector and a family of future
geometric inductions. The right side of the estimate uses the actual
ratio of base lengths. -/
theorem HasLaw.preimages (ho : Ordinary 0 1 T) (hl : Live h.preserves f)
    (hr : ∀ i, 0 < r i)
    (hm : HasLaw T L r (dualVectorSpectralMeasure (action h.unitary) f) ν)
    {P : ℕ → Layout ι} {C : ℕ → Base} (I : ∀ n, Induction L (P n) (C n))
    (ha : ∀ n, (I n).Area) :
    ∃ (M : ℝ) (k : ι → Lp ℂ 2 ν) (kn : ℕ → ι → Lp ℂ 2 ν), (∃ i, k i ≠ 0) ∧
      (∀ n, ∀ᵐ χ ∂ν, ∀ i, k i χ =
        ∑ j, conj (matrix Track.basis (twist χ) (I n).word j i) * kn n j χ) ∧
      (∀ n, (C n).a⁻¹ * ∑ j, ‖kn n j‖ ^ 2 ≤ M) := by
  have := uniform_prob
  obtain ⟨D,hD⟩ := hm.track hr
  obtain ⟨i₀⟩ := L.nonempty
  exact Local.adjoint_data h.preserves h.unitary_eq hl.seen L.preserves L.onto L.src_meas
    D.clocks (AddMonoidHom.id _) Function.surjective_id hD Track.basis
    (D.charts_clock h ho).some i₀ (D.witness h ho i₀).some (fun n => (I n).floors (ha n))
    (fun n => (inv_pos.mpr (C n).pos).le) (fun n => ((I n).floors_mass (ha n)).le)

/-- The local lower bound for any compatible conditional law, with no
uniformity in the state required. -/
theorem HasLaw.mass (ho : Ordinary 0 1 T) (hl : Live h.preserves f)
    (hr : ∀ i, 0 < r i)
    (hm : HasLaw T L r (dualVectorSpectralMeasure (action h.unitary) f) ν)
    {P : ℕ → Layout ι} {C : ℕ → Base} (I : ∀ n, Induction L (P n) (C n))
    (ha : ∀ n, (I n).Area)
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ n i j, δ * L.w i ≤ (P n).w j) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ χ, Mass.size (matrix Track.basis (twist χ) (I n).word)
      (P n).w L.w (C n).a⁻¹ ∂ν := by
  obtain ⟨M,k,kn,hk,he,hkn⟩ := hm.preimages ho hl hr I ha
  exact Mass.adjoint_lower (fun n χ => matrix Track.basis (twist χ) (I n).word) k kn
    (fun n => inv_pos.mpr (C n).pos) L.pos hδ hw hk he hkn
    (fun _ => Local.size_integrable _ _ _ _ _)

/-- Integration only uses measurability and integrability of the actual
phase averages, not measurable choices of the adjoint preimages. -/
theorem global_mass {X : Type*} [MeasurableSpace X] {μ : Measure X} [NeZero μ]
    (ho : Ordinary 0 1 T) (hl : Live h.preserves f)
    {K : X → Layout ι} {s : X → ι → ℝ} (hs : ∀ x i, 0 < s x i)
    {ρ : X → Measure (Phase (ι → ℤ))} [∀ x, IsFiniteMeasure (ρ x)]
    (hm : ∀ᵐ x ∂μ, HasLaw T (K x) (s x) (dualVectorSpectralMeasure (action h.unitary) f) (ρ x))
    {P : X → ℕ → Layout ι} {C : X → ℕ → Base}
    (I : ∀ x n, Induction (K x) (P x n) (C x n))
    (ha : ∀ x n, (I x n).Area)
    (hw : ∀ x, ∃ δ : ℝ, 0 < δ ∧ ∀ n i j, δ * (K x).w i ≤ (P x n).w j)
    (hi : ∀ n, Integrable (fun x =>
      ∫ χ, Mass.size (matrix Track.basis (twist χ) (I x n).word)
        (P x n).w (K x).w (C x n).a⁻¹ ∂ρ x) μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ x, ∫ χ,
      Mass.size (matrix Track.basis (twist χ) (I x n).word)
        (P x n).w (K x).w (C x n).a⁻¹ ∂ρ x ∂μ := by
  apply Mass.global_lower hi
  filter_upwards [hm] with x hx
  obtain ⟨δ,hδ,hw'⟩ := hw x
  exact hx.mass ho hl (hs x) (I x) (ha x) hδ hw'

end IET.Chart

end
