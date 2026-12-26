module
public import IET.LocalField
public import IET.ChartTower
public import IET.TestTravel

/-! # The measurable rational line in the marked interval-exchange process -/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics.Mark

open IET.Boundary IET.Clock IET.Prefix Filter MeasureTheory Mixing IET.QuotientLine
open IET.Extraction IET.Tests
open scoped Topology Classical Matrix
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N k a t : ℕ} (M : Mark T ι σ m c N k a t)

local notation "Ω" => X T ι σ m c N
local notation "K" => Scalars k
local notation "φ" => algebraMap (Polys k) (Scalars k)

def α : Motion M.fieldStep (ι → K) :=
  fun x => Tests.forward (Slide.Change.scalars (M.polys x)) (slide x) φ (M.gains x)

def β : Motion M.fieldStep (ι → K) :=
  fun x => Tests.backward (Slide.Change.scalars (M.polys x)) (slide x) φ (M.gains x)

theorem fixes_growth (x : Ω) : M.fieldStep x (growth k x) = growth k x := by
  have h := (M.pulls x).monomial 0 (((base x).a⁻¹ : ℝ) : ℂ)
  rw [map_zero] at h
  exact h

theorem nonzero_growth (k : ℕ) (x : Ω) : growth k x ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polys k) (Scalars k))).mpr
    (Pairing.multiplier_ne x)

variable [Fact (0 < c)] {μ : Measure (X T ι σ m c N)} [IsProbabilityMeasure μ] {L : ℝ}
  [MeasurableSpace Circle] [BorelSpace Circle] [IsProbabilityMeasure σ]
  {M} (P : M.Pairing μ L)

include P

set_option maxHeartbeats 950000 in
theorem Pairing.line (hμ : MeasurePreserving shift μ μ) (hd : Rajchman σ) (hL : 0 ≤ L)
    (hr : ∀ᵐ x ∂μ, M.Ready x) (hb : ∀ x : Ω, Tendsto (dilation x) atTop atTop) :
    ∃ U ℓ, Line μ shift (rational Ω (Lattice k) K) (motion M.α M.β) U ℓ (growth k) := by
  obtain ⟨U,C,hU,hC,h⟩ := select_trace M.evalA M.measurable_eval P.κ P.J P.measurable_J
  have hh : ∀ᵐ x ∂μ, ∃ s : Law (Polys k) (Phase (Lattice a) × Phase (Lattice t)),
      s.good = ae (P.κ x) ∧ s.ev = M.eval ∧ U x = Slide.domain s (P.J x) ∧
        ∃ W : Slide.Witness s (P.J x), W.C = C x := by
    filter_upwards [P.witnesses hd hL hr hb] with x hx
    obtain ⟨s,hg,he,hw⟩ := hx
    exact ⟨s,hg,he,h x s (fun y => congrFun he y) hg hw⟩
  apply Tests.line μ shift M.fieldStep M.α M.β (growth k) hU hC
  · filter_upwards [hh] with x hx
    obtain ⟨s,_,_,hs,W,hw⟩ := hx
    rw [hs,← hw]
    exact W.normalized
  · exact Eventually.of_forall (nonzero_growth k)
  · filter_upwards [hh,hμ.quasiMeasurePreserving.ae hh,P.changes hμ hr] with x hx hy ht A
    obtain ⟨s,hg,he,hu,W,hw⟩ := hx
    obtain ⟨s',hg',he',hu',W',hw'⟩ := hy
    obtain ⟨Q,hq⟩ := ht s s' hg he hg' he'
    have hh := Q.tracks (slide x) (M.gains x) (multiplier_ne (k := k) x) hq W W' A
    let τ := Slide.Change.scalars (M.polys x)
    let D := (slide x).carry τ φ (M.gains x) A
    refine ⟨D, move_carry τ (slide x) φ (M.gains x) A, ?_, ?_⟩
    · rw [hu,hu']
      exact hh.1
    intro ha
    rw [hu] at ha
    have hv : τ (Slide.evalFrame W'.C D) = growth k x * Slide.evalFrame W.C A := hh.2.1 ha
    rw [hw',hw] at hv
    have hh' := congrArg (M.fieldStep x) hv
    rw [map_mul,M.fixes_growth] at hh'
    exact (τ.symm_apply_apply _).symm.trans hh'

end IET.Chart.Dynamics.Mark
end
