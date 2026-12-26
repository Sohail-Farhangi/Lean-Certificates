module

public import IET.LocalAverage
public import IET.LocalPositive

/-!
# A nonzero test from a reference branch

Each reference block consists of the first q levels over a subset of
one original letter. The escape estimate is obtained from the tower,
not assumed. The continuous test is chosen once for the whole sequence.
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory Set IET.OneLetter
open scoped InnerProductSpace Topology ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ω : Measure Y} {t : Tower μ ω} {T : X → X}

theorem Piece.mass {D : Set Y} {z : Y → X} {E : Set X} {a : ℝ}
    (p : Piece μ ω a D z E) : μ.real E = a * ω.real D := by
  have h := congrArg (fun m : Measure X => m univ) p.scale
  simp [Measure.smul_apply, Measure.map_apply p.meas] at h
  rw [measureReal_def, ← h, ENNReal.toReal_mul, ENNReal.toReal_ofReal p.pos.le]
  rfl

/-- Within this partial tower a single application of the original map
advances the level, except on the final level. -/
def Tower.Advances (t : Tower μ ω) (T : X → X) : Prop :=
  ∀ i j : Fin t.q, i.val + 1 = j.val → T ∘ t.view i =ᵐ[ω.restrict t.good] t.view j

namespace Reference

theorem next_measure (r : Reference t) (hT : Measurable T) (hs : t.Advances T)
    {i j : Fin t.q} (h : i.val + 1 = j.val) :
    (μ.restrict (r.part i)).map T = μ.restrict (r.part j) := by
  rw [← (r.piece i).scale, Measure.map_smul _ hT.aemeasurable, Measure.map_map hT (r.piece i).meas,
    Measure.map_congr ((hs i j h).filter_mono (ae_mono (Measure.restrict_mono r.sub le_rfl))),
    (r.piece j).scale]

theorem no_escape (r : Reference t) (hT : Measurable T) (hs : t.Advances T)
    {i j : Fin t.q} (h : i.val + 1 = j.val) :
    μ.real (r.part i \ T ⁻¹' r.block) = 0 := by
  have he := congrArg (fun m : Measure X => m r.blockᶜ) (r.next_measure hT hs h)
  rw [Measure.map_apply hT r.measurable.compl, Measure.restrict_apply' (r.piece i).dst,
    Measure.restrict_apply' (r.piece j).dst, inter_comm _ (r.part i)] at he
  have h0 : r.blockᶜ ∩ r.part j = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => hx.1 (mem_iUnion.mpr ⟨j, hx.2⟩)
  rw [h0, measure_empty] at he
  exact congrArg ENNReal.toReal he

variable [IsFiniteMeasure μ]

theorem mass (r : Reference t) : μ.real r.block = (t.a * t.q) * ω.real r.base := by
  rw [block, measureReal_iUnion_fintype r.disjoint (fun l => (r.piece l).dst)]
  simp_rw [fun l => (r.piece l).mass]
  simp
  ring

/-- Only one level of the tower can escape. -/
theorem escape (r : Reference t) (hT : Measurable T) (hs : t.Advances T) (hq : 0 < t.q) :
    μ.real (r.block \ T ⁻¹' r.block) ≤ t.a * ω.real r.base := by
  let last : Fin t.q := ⟨t.q - 1, by omega⟩
  have hsub : r.block \ T ⁻¹' r.block ⊆ ⋃ i, r.part i \ T ⁻¹' r.block := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hi, hx'⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  rw [Finset.sum_eq_single last]
  · exact (measureReal_mono sdiff_subset).trans_eq (r.piece last).mass
  · intro i _ hi
    have hl : i.val ≠ t.q - 1 := fun he => hi (Fin.ext he)
    exact r.no_escape hT hs (j := ⟨i.val + 1, by omega⟩) rfl
  · simp

variable {u : ℕ → Tower μ ω}

/-- Positive-mass partial towers above one letter see a uniform amount
of the given vector. -/
theorem lower (r : ∀ n, Reference (u n)) (hT : MeasurePreserving T μ μ)
    (hs : ∀ n, (u n).Advances T) (hq : ∀ n, 0 < (u n).q)
    (ha : Tendsto (fun n => (u n).a) atTop (𝓝 0))
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hsize : Tendsto (fun n => (u n).a * (u n).q) atTop (𝓝 c))
    (hm : Tendsto (fun n => ω.real (r n).base) atTop (𝓝 d))
    {f : Lp ℂ 2 μ} (hf : FullSupport T f) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b ≤ ‖cut μ (r n).measurable f‖ := by
  apply observation_lower hT hf (fun n => (r n).measurable)
    (m := c*d/2) _ (half_pos (mul_pos hc hd))
  · have hlim : Tendsto (fun n => μ.real (r n).block) atTop (𝓝 (c*d)) := by
      simp_rw [mass]
      exact hsize.mul hm
    exact (hlim.eventually (lt_mem_nhds (half_lt_self (mul_pos hc hd)))).mono fun _ h => h.le
  · exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => (r n).escape hT.measurable (hs n) (hq n)) (by simpa using ha.mul hm)

variable [MetricSpace X] [BorelSpace X] [WeaklyLocallyCompactSpace X] [μ.Regular]

/-- A bounded profile, constant on each reference level, approximates
the restriction of any given L² function uniformly in all late towers.
Only the diameters of the reference levels have to shrink. -/
theorem approximate (r : ∀ n, Reference (u n)) (z : ∀ n, Fin (u n).q → X)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ l, ∀ x ∈ (r n).part l, dist (z n l) x < δ)
    (f : Lp ℂ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : X → ℂ) (M : ℝ), Continuous g ∧ (∀ x, ‖g x‖ ≤ M) ∧
      ∀ᶠ n in atTop, ‖(r n).profile (g ∘ z n) - cut μ (r n).measurable f‖ ≤ ε := by
  obtain ⟨g, hg₁, hg₂, hg₃, hg₄⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε))
  obtain ⟨M, hM⟩ := hg₁.exists_bound_of_continuous hg₃
  refine ⟨g, M, hg₃, hM, ?_⟩
  let v := hg₄.toLp g
  have hv : v =ᵐ[μ] g := hg₄.coeFn_toLp
  have hdiff : ‖f - v‖ ≤ ε / 2 := by
    have he : ⇑(f - v) =ᵐ[μ] ⇑f - g :=
      (Lp.coeFn_sub f v).trans (EventuallyEq.rfl.sub hv)
    rw [Lp.norm_def, eLpNorm_congr_ae he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₂).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  let c : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  let η := (ε / 2) / (c+1)
  have hη : 0 < η := by unfold η; positivity
  have he : c * η ≤ ε / 2 := by
    calc
      c * η ≤ (c + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨δ, hδ, hgu⟩ := Metric.uniformContinuous_iff.mp
    (hg₁.uniformContinuous_of_continuous hg₃) η hη
  filter_upwards [hsmall δ hδ] with n hn
  let w := (r n).profile (g ∘ z n)
  let R := cut μ (r n).measurable
  have herror : ‖w - R v‖ ≤ ε/2 := by
    apply le_trans _ he
    apply Lp.norm_le_of_ae_bound hη.le
    have hr : R v =ᵐ[μ] (r n).block.indicator v := cutFn_ae (r n).measurable _
    filter_upwards [Lp.coeFn_sub w (R v), (r n).profile_ae (g ∘ z n), hr, hv] with x hx hw hu hvg
    rw [hx, Pi.sub_apply, hu]
    by_cases hb : x ∈ (r n).block
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hb
      rw [indicator_of_mem hb, hvg, show w x = g (z n l) from hw.1 l hl, ← dist_eq_norm]
      exact (hgu (hn l x hl)).le
    · rw [indicator_of_notMem hb, show w x = 0 from hw.2 hb, sub_zero, norm_zero]
      exact hη.le
  have herror' : ‖R v - R f‖ ≤ ε/2 := by
    rw [norm_sub_rev, ← map_sub]
    exact (norm_cutFn_le (r n).measurable _).trans hdiff
  exact (norm_sub_le_norm_sub_add_norm_sub w (R v) (R f)).trans <|
    (add_le_add herror herror').trans_eq (add_halves _)

end Reference

end IET.Local

end
