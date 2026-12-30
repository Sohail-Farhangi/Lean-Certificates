module

public import Sharp.GaussianEvents
public import Sharp.TimeChange

/-! # Proposition 4.1 and its countable group extension -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Sharp

variable {G : Type} [AddGroup G] [Countable G] {c : G → ℝ}
  {E : Set G} {a t : ℝ}

set_option maxHeartbeats 650000 in
theorem obstruction_not_nice (hc : Covariance c) (hr : ∀ r ∈ E, c r = -a)
    (ha : a < 1) (ht : 0 ≤ t) (ht' : t < 2/(1-a)) :
    ¬ GroupNice E t := by
  intro h
  obtain ⟨ν,hν⟩ := hc.realize
  obtain ⟨u,hu,hle⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tail_ratio ht').eventually_lt_const zero_lt_one)).exists
  have hl := hν.exceed_lower hc hu
  have hp := tailLower_pos hu
  have hlt := ((div_lt_one (Real.rpow_pos_of_pos hp t)).mp hle).trans_le
    (Real.rpow_le_rpow hp.le hl ht)
  obtain ⟨r,hr',_,hgt⟩ := h (X := G → ℝ) ν.toMeasure hν.system (exceed (G := G) u) (measurable_exceed u)
    (hp.trans_le hl) (tailUpper (2/(1-a)) u) hlt ∅ finite_empty
  exact hgt.not_ge (hν.exceed_upper hc (hr r hr') ha hu)

set_option maxHeartbeats 650000 in
/-- The countable group version mentioned in the last remark of Appendix B. -/
theorem gaussian_group (hE : E.Nonempty) (hc : Covariance c) (hr : ∀ r ∈ E, c r = -a)
    (_ha₀ : 0 ≤ a) (ha : a < 1) :
    (∃ (ν : ProbabilityMeasure (G → ℝ)) (S : Action G ν.toMeasure) (A : ℝ → Set (G → ℝ)),
      (∀ u, MeasurableSet (A u)) ∧
      (∀ u ≥ 1, tailLower u ≤ ν.toMeasure.real (A u) ∧
        ∀ r ∈ E, corr ν.toMeasure (A u) (S.T r) ≤ tailUpper (2/(1-a)) u) ∧
      ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) →
        Tendsto (fun u => sSup ((fun r => corr ν.toMeasure (A u) (S.T r) /
          ν.toMeasure.real (A u) ^ t) '' E)) atTop (𝓝 0)) ∧
    ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) → ¬ GroupNice E t := by
  obtain ⟨ν,hν⟩ := hc.realize
  refine ⟨⟨ν,hν.system,exceed,measurable_exceed,fun u hu =>
    ⟨hν.exceed_lower hc hu,fun r h => hν.exceed_upper hc (hr r h) ha hu⟩,?_⟩,
    fun t ht hq => obstruction_not_nice hc hr ha (by linarith : 0 ≤ t) hq⟩
  intro t ht hq
  exact tail_sup_limit (q := 2/(1-a)) (t := t) hE (fun u => ν.toMeasure.real (exceed u))
    (fun u r => corr ν.toMeasure (exceed u) (hν.system.T r)) (fun _ hu => hν.exceed_lower hc hu)
    (fun _ hu r h => ⟨measureReal_nonneg,hν.exceed_upper hc (hr r h) ha hu⟩)
    (by linarith) hq

set_option maxHeartbeats 650000 in
/-- Proposition 4.1 with a single invertible transformation for the entire family of events. -/
theorem gaussian_obstruction {R : Set ℕ} {c : ℤ → ℝ} (hR : R.Nonempty) (hc : Covariance c)
    (hr : ∀ r ∈ R, c r = -a) (_ha₀ : 0 ≤ a) (ha : a < 1) :
    (∃ (ν : ProbabilityMeasure (ℤ → ℝ)) (T : (ℤ → ℝ) ≃ᵐ (ℤ → ℝ)) (A : ℝ → Set (ℤ → ℝ)),
      MeasurePreserving T ν.toMeasure ν.toMeasure ∧ (∀ u, MeasurableSet (A u)) ∧
      (∀ u ≥ 1, tailLower u ≤ ν.toMeasure.real (A u) ∧
        ∀ r ∈ R, corr ν.toMeasure (A u) ((T : _ → _)^[r]) ≤ tailUpper (2/(1-a)) u) ∧
      ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) →
        Tendsto (fun u => sSup ((fun r => corr ν.toMeasure (A u) ((T : _ → _)^[r]) /
          ν.toMeasure.real (A u) ^ t) '' R)) atTop (𝓝 0)) ∧
    ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) → ¬ Nice R t := by
  obtain ⟨ν,hν⟩ := hc.realize
  let T := hν.system
  have he (u) (hu : 1 ≤ u) (r) (h : r ∈ R) :
      corr ν.toMeasure (exceed u) ((T.T 1)^[r]) ≤ tailUpper (2/(1-a)) u := by
    rw [T.iter]
    exact hν.exceed_upper hc (hr r h) ha hu
  refine ⟨⟨ν,T.equiv 1,exceed,T.mp 1,measurable_exceed,
    fun u hu => ⟨hν.exceed_lower hc hu,he u hu⟩,?_⟩,?_⟩
  · intro t ht hq
    exact tail_sup_limit (q := 2/(1-a)) (t := t) hR (fun u => ν.toMeasure.real (exceed u))
      (fun u r => corr ν.toMeasure (exceed u) ((T.T 1)^[r])) (fun _ hu => hν.exceed_lower hc hu)
      (fun _ hu r h => ⟨measureReal_nonneg,he _ hu r h⟩) (by linarith) hq
  · intro t ht hq h
    refine obstruction_not_nice hc ?_ ha (by linarith : 0 ≤ t) hq h.integer
    rintro _ ⟨r,hr',rfl⟩
    exact hr r hr'

end Sharp
