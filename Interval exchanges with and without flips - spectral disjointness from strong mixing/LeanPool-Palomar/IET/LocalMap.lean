module

public import IET.LocalWeak
public import IET.ClockPhase

/-!
# Local map from bounded observations along the original clock

The hypotheses concern the finite towers: a bounded sequence of observations,
one non-vanishing test, and transport on moving tests. In particular there
is no assumed weak convergence of operators and no choice of local map.
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory Mixing IET.Boundary IET.Clock
open scoped InnerProductSpace Topology

variable {H E G Δ ι : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [AddCommGroup G] [AddCommGroup Δ]

/-- Tests transported on a branch can move with the chart. -/
def ApproxTransport (step : ι → H → H → Prop)
    (A : ℕ → E →L[ℂ] H) (U : E ≃ₗᵢ[ℂ] E) (k : ℕ → ι → ℤ) : Prop :=
  ∀ i s t, step i s t → ∃ u v : ℕ → H, Tendsto u atTop (𝓝 s) ∧ Tendsto v atTop (𝓝 t) ∧
    ∀ᶠ n in atTop, ∀ F, ⟪u n, A n (action U (.ofAdd (k n i)) F)⟫_ℂ = ⟪v n, A n F⟫_ℂ

variable {ν : Measure (Phase Δ)} [IsFiniteMeasure ν]

/-- The limiting transport law, tested on each branch. -/
def Transport (step : ι → H → H → Prop) (gain : ι → Δ)
    (T : Lp ℂ 2 ν →L[ℂ] H) : Prop :=
  ∀ i s t, step i s t → ∀ p, ⟪s, T (phaseShift ν (gain i) p)⟫_ℂ = ⟪t, T p⟫_ℂ

/-- Linear, continuous extension of an identity checked on the monomials. -/
theorem phase_test [Countable Δ] (π : G →+ Δ) (hp : Function.Surjective π)
    (T : Lp ℂ 2 ν →L[ℂ] H) (s t : H) (b : Δ)
    (h : ∀ a, ⟪s, T (phaseVec ν (b + π a))⟫_ℂ = ⟪t, T (phaseVec ν (π a))⟫_ℂ) :
    ∀ p, ⟪s, T (phaseShift ν b p)⟫_ℂ = ⟪t, T p⟫_ℂ := by
  let R : Set (Lp ℂ 2 ν) := {p | ⟪s, T (phaseShift ν b p)⟫_ℂ = ⟪t, T p⟫_ℂ}
  have hc : IsClosed R :=
    isClosed_eq (continuous_const.inner (T.continuous.comp (phaseShift ν b).continuous))
      (continuous_const.inner T.continuous)
  have hs : (Submodule.span ℂ (Set.range (fun a => phaseVec ν (π a))) :
      Set (Lp ℂ 2 ν)) ⊆ R := by
    intro p hmem
    change ⟪s, T (phaseShift ν b p)⟫_ℂ = ⟪t, T p⟫_ℂ
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [phaseShift_apply, h]
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add, map_add, map_add, inner_add_right, inner_add_right, hx, hy]
    | smul _ _ _ hx => rw [map_smul, map_smul, map_smul, inner_smul_right, inner_smul_right, hx]
  exact fun p => closure_minimal hs hc (phaseVec_dense ν π hp p)

/-- Construct the bounded local map. A lower bound, not necessarily a
limit, suffices for the positive observation; the same map works for
every transported pair of tests. -/
theorem local_map [CompleteSpace E] [CompleteSpace H] [Countable Δ]
    (U : E ≃ₗᵢ[ℂ] E) (f : E) (A : ℕ → E →L[ℂ] H)
    (h : ℕ → G →+ ℤ) (π : G →+ Δ) (hp : Function.Surjective π)
    (hM : HasMoments (dualVectorSpectralMeasure (action U) f) h π ν)
    (g : ι → G) (step : ι → H → H → Prop)
    (htr : ApproxTransport step A U (fun n i => h n (g i)))
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ C)
    {s : H} {d : ℝ} (hd : 0 < d) (hs : ∀ᶠ n in atTop, d ≤ ‖⟪s, A n f⟫_ℂ‖) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] H, ‖T‖ ≤ C ∧ ⟪s, T (phaseVec ν 0)⟫_ℂ ≠ 0 ∧
      Transport step (π ∘ g) T := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let X (n : ℕ) (a : G) := action U (.ofAdd (h n a)) f
  obtain ⟨T, hT, hw⟩ := weak_extension u A X (fun a => phaseVec ν (π a)) hC
    (hA.filter_mono hu) (fun a b => (gram_limit U f hM a b).mono_left hu) (phaseVec_dense ν π hp)
  refine ⟨T, hT, ?_, ?_⟩
  · have hl : Tendsto (fun n => ⟪s, A n f⟫_ℂ) (u : Filter ℕ)
        (𝓝 ⟪s, T (phaseVec ν 0)⟫_ℂ) := by simpa [X] using hw 0 s
    exact norm_pos_iff.mp (hd.trans_le <| ge_of_tendsto hl.norm (hs.filter_mono hu))
  intro i s t hi
  obtain ⟨a, b, ha, hb, hEq⟩ := htr i s t hi
  have hB (z : G) : ∀ᶠ n in (u : Filter ℕ), ‖A n (X n z)‖ ≤ C * ‖f‖ := by
    filter_upwards [hA.filter_mono hu] with n hn
    simpa only [X, LinearIsometryEquiv.norm_map] using (A n).le_of_opNorm_le hn (X n z)
  apply phase_test π hp
  intro z
  change ⟪s, T (phaseVec ν (π (g i) + π z))⟫_ℂ = _
  rw [← map_add]
  refine tendsto_nhds_unique
    ((hw (g i + z)).moving_test (ha.mono_left hu) (hB _))
    (((hw z).moving_test (hb.mono_left hu) (hB _)).congr' ?_)
  filter_upwards [hEq.filter_mono hu] with n hn
  dsimp only [X]
  rw [map_add, ofAdd_add, map_mul]
  exact (hn _).symm

end IET.Local

end
