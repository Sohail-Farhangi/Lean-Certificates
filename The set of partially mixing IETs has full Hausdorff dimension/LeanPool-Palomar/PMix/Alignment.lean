module

public import PMix.NearBound
public import PMix.Cluster
public import PMix.Statement

/-! # Maximization over the different extraction times (§15)

For every comparison it suffices to furnish large integers giving as
much alignment as required on the original interval. Their rates, and
even the maximizing parameter, need not be uniform in the comparison.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace PMix

/-- A lower bound on the mass attainable in every diagonal tube at
arbitrarily large times. No claim is made at radius zero. -/
def AttainsNear (T : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ b : ℝ, b < r → ∀ e : ℝ, 0 < e → ∀ N : ℕ,
    ∃ n : ℕ, N ≤ n ∧ b < μ.real (nearSet T n e)

variable {T : ℝ → ℝ} {r α : ℝ}

theorem AttainsNear.choose (h : AttainsNear T r) :
    ∃ (q : ℕ → ℕ) (δ : ℕ → ℝ), Tendsto q atTop atTop ∧ Tendsto δ atTop (𝓝 0) ∧
      r ≤ liminf (nearMass T q δ univ) atTop := by
  let δ : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ j
  have hd : ∀ j : ℕ, 0 < δ j := fun j ↦ pow_pos (by norm_num) j
  have hd0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose q hq hq' using fun j : ℕ ↦ h _ (sub_lt_self r (hd j)) _ (hd j) j
  refine ⟨q, δ, tendsto_atTop_mono hq tendsto_id, hd0, ?_⟩
  rw [le_liminf_iff (nearMass_above T q δ univ).isCoboundedUnder_ge
    (nearMass_below T q δ univ)]
  intro b hb
  filter_upwards [hd0.eventually (gt_mem_nhds (sub_pos.mpr hb))] with j hj
  simpa only [nearMass, univ_inter] using (lt_sub_comm.mp hj).trans (hq' j)

theorem AttainsNear.bound (h : AttainsNear T r)
    (hT : MeasurePreserving T μ μ) (hpm : PM T α) : r ≤ 1 - α := by
  obtain ⟨q, δ, hq, hd, hn⟩ := h.choose
  have hl := (hn.trans (liminf_le_limsup (nearMass_above T q δ univ)
    (nearMass_below T q δ univ))).trans (hpm.near_bound hT hq hd MeasurableSet.univ)
  simpa [probReal_univ] using hl

theorem attainsNear_sup (S : Set ℝ) (hne : S.Nonempty)
    (h : ∀ r ∈ S, AttainsNear T r) : AttainsNear T (sSup S) := by
  intro b hb
  obtain ⟨r, hr, hbr⟩ := exists_lt_of_lt_csSup hne hb
  exact h r hr b hbr

theorem PM.pr_of_attains (hpm : PM T α) (hT : MeasurePreserving T μ μ)
    (h : AttainsNear T (1 - α)) : PR T (1 - α) := by
  obtain ⟨q, δ, hq, hd, hn⟩ := h.choose
  exact hpm.pr_of_near hT hq hd hn

/-- The extraction criterion: the times producing near returns need not
be the times producing the tested cluster value. -/
theorem simultaneous_of_alignments (hT : MeasurePreserving T μ μ)
    (hp : hasPM T) (hpos : ∃ a : ℝ, 0 < a ∧ AttainsNear T a)
    (halign : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      ∀ x : ℝ, MapClusterPt x atTop (corr T A B) →
        ∃ r : ℝ, AttainsNear T r ∧ (1 - r) * μ.real A * μ.real B ≤ x) :
    simultaneous T := by
  obtain ⟨β, hb, _, hpm⟩ := hp
  obtain ⟨a, ha, haa⟩ := hpos
  let S := {r : ℝ | AttainsNear T r}
  have hne : S.Nonempty := ⟨a, haa⟩
  have hmax : AttainsNear T (sSup S) := attainsNear_sup S hne fun _ h ↦ h
  have hR := hmax.bound hT hpm
  have hS : BddAbove S := ⟨1 - β, fun _ h ↦ AttainsNear.bound h hT hpm⟩
  have hR' : 0 < sSup S := ha.trans_le (le_csSup hS haa)
  have hstar : PM T (1 - sSup S) := by
    rw [pm_iff_cluster]
    intro A B hA hB x hx
    obtain ⟨r, hr, hle⟩ := halign A B hA hB x hx
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (le_csSup hS hr) _) measureReal_nonneg)
        measureReal_nonneg) hle
  refine ⟨1 - sSup S, by linarith, by linarith, hstar, hstar.pr_of_attains hT ?_⟩
  rwa [sub_sub_cancel]

end PMix
