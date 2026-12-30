module

public import Sharp.Tensor

/-! # Removing the constant at the endpoint exponent -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Real Filter Topology

namespace Sharp

variable {s a : ℝ} {b : ℕ → Block} {M : ℕ → ℝ}

/-- A constant strictly greater than zero disappears on taking all Cartesian powers. -/
theorem tensor_eventually (ha : 0 < a)
    (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (he : Tendsto (fun j => (b j).err) atTop (𝓝 0))
    (hm : ∀ j, 0 ≤ M j)
    (h : ∀ j k, 2 ^ (1-(b j).p) * a ^ ((k:ℕ)*(b j).p) - (b j).err ≤ M j ^ k)
    {u : ℝ} (hu : u < a ^ s) :
    ∀ᶠ j in atTop, u < M j := by
  by_cases hu' : u < 0
  · exact Eventually.of_forall fun j => hu'.trans_le (hm j)
  have hu0 := not_lt.mp hu'
  have ha' : 0 < a ^ s := Real.rpow_pos_of_pos ha _
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hu0 ha'.le)
    ((div_lt_one ha').mpr hu)
  obtain ⟨k,hk⟩ := (hlim.eventually_lt_const
    (show (0:ℝ) < 2 ^ (1-s) by positivity)).exists
  rw [div_pow, div_lt_iff₀ (by positivity), ← Real.rpow_mul_natCast ha.le, mul_comm s] at hk
  have t : Tendsto (fun j => (2:ℝ) ^ (1-(b j).p) * a ^ ((k:ℝ)*(b j).p) - (b j).err)
      atTop (𝓝 ((2:ℝ) ^ (1-s) * a^((k:ℝ)*s))) := by
    simpa only [sub_zero] using (((tendsto_const_nhds (x := (2:ℝ))).rpow
      (tendsto_const_nhds.sub hp) (Or.inl (by norm_num))).mul
      ((tendsto_const_nhds (x := a)).rpow (hp.const_mul (k:ℝ)) (Or.inl ha.ne'))).sub he
  filter_upwards [t.eventually_const_lt hk] with j hj
  by_contra! h'
  exact (hj.trans_le (h j k)).not_ge (pow_le_pow_left₀ (hm j) h' k)

/-- The liminf conclusion of Proposition 2.2, for an arbitrary sequence of admissible blocks. -/
theorem tensor_liminf (ha : 0 ≤ a) (hs : 0 < s)
    (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (he : Tendsto (fun j => (b j).err) atTop (𝓝 0))
    (hm : ∀ j, 0 ≤ M j) (hm' : ∀ j, M j ≤ 1)
    (h : ∀ j k, 2 ^ (1-(b j).p) * a ^ ((k:ℕ)*(b j).p) - (b j).err ≤ M j ^ k) :
    a ^ s ≤ liminf M atTop := by
  have hub := (isBoundedUnder_of_eventually_le (Eventually.of_forall (f := atTop) hm')).isCoboundedUnder_ge
  rcases ha.eq_or_lt with h0|h0
  · rw [← h0, Real.zero_rpow hs.ne']
    exact le_liminf_of_le hub (Eventually.of_forall hm)
  · exact le_of_forall_lt_imp_le_of_dense fun u hu => le_liminf_of_le hub
      ((tensor_eventually h0 hp he hm h hu).mono fun _ h' => h'.le)

end Sharp
