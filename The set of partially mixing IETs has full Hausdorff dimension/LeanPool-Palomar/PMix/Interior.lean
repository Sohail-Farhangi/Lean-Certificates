module

public import PMix.Diffuse

/-! # Vanishing mass at every interior frequency -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window MeasureTheory Filter Real
open scoped Classical Topology
namespace PMix.Cascade

variable {k : ℕ} {H : ℕ → Row k} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {p : ℕ} {η β c C ρ : ℝ} {S : Set ℝ}

theorem GridEstimate.singleton (g : GridEstimate ν H p (η/2/2) β c C)
    (hi : Initial H η ρ p S) (he : 0 < η) (hb : 0 < β) (hc : 0 < c) (hr : 0 < ρ)
    {x : ℝ} (hx : x ∈ S) : ν {x} = 0 := by
  have hs : Tendsto (fun n : ℕ ↦ n-p) atTop atTop :=
    tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (p+b)).mono fun n h ↦ by omega
  have ht : Tendsto (fun n : ℕ ↦ -c * (ρ * ↑(n-p))) atTop atBot := by
    simp only [neg_mul]
    exact tendsto_neg_atTop_atBot.comp
      (((tendsto_natCast_atTop_atTop.comp hs).const_mul_atTop hr).const_mul_atTop hc)
  have hv := (Real.tendsto_exp_atBot.comp ht).mul_const C
  rw [zero_mul] at hv
  apply (measureReal_eq_zero_iff (measure_ne_top ν {x})).mp
  refine le_antisymm (ge_of_tendsto hv ?_) measureReal_nonneg
  filter_upwards [hi,eventually_ge_atTop p] with m hm hpm
  refine g.small (s:=p) (j:=m) (d:=ρ*↑(m-p)) le_rfl hpm (measurableSet_singleton _) ?_ ?_
  · rintro _ rfl _ rfl _
    simpa [scale] using hb
  rintro _ rfl
  apply (hm _ hx).trans
  unfold weight Tower.violations
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi'
  obtain ⟨hi',hf⟩ := Finset.mem_filter.mp hi'
  exact Finset.mem_filter.mpr ⟨hi',fun z hz ↦
    (half_le_self (half_pos he).le).trans_lt (hf z hz)⟩

end PMix.Cascade
