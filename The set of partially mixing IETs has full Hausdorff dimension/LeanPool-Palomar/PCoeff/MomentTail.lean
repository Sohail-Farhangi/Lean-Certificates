module

public import PCoeff.Moments

/-! # A uniform left interval of summability -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Speed
open Real Finset
open scoped Classical
variable {ι : Type*} {w s : ι → ℝ} {D ρ A K σ : ℝ}


theorem Fast.moment (h : Fast w s D ρ A K) (hs : 0 ≤ σ) (ht : ρ*D^σ < 1) :
    Summable (fun i ↦ w i * s i ^ σ) := by
  have hd := zero_lt_one.trans h.growth
  have ha := h.origin
  have hK := h.size
  have hr := h.ratio.1
  have hf := (summable_geometric_of_lt_one (by positivity) ht).mul_left (K*(A*D)^σ)
  refine summable_of_sum_le (c := K*A^σ + ∑' j : ℕ, K*(A*D)^σ*(ρ*D^σ)^j)
    (fun i ↦ mul_nonneg (h.nn i) (Real.rpow_nonneg (h.pos i).le _)) ?_
  intro E
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((∑ i ∈ E, s i)/A) h.growth
  refine (h.truncate hs n E ?_).trans (add_le_add le_rfl
    (hf.sum_le_tsum (range n) (fun _ _ ↦ by positivity)))
  intro i hi
  exact (single_le_sum (fun i _ ↦ (h.pos i).le) hi).trans ((div_lt_iff₀' ha).mp hn).le

theorem Fast.moments (h : Fast w s D ρ A K) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), Summable (fun i ↦ w i * s i ^ σ) := by
  have hd := zero_lt_one.trans h.growth
  have hc : Continuous (fun t : ℝ ↦ ρ*D^t) :=
    continuous_const.mul (continuous_const.rpow continuous_id (fun _ ↦ Or.inl hd.ne'))
  have hh : ρ*D^(0:ℝ) < 1 := by simpa using h.ratio.2
  filter_upwards [(hc.continuousWithinAt (s:=Ioi 0)).eventually (gt_mem_nhds hh),
    self_mem_nhdsWithin] with σ hσ hp
  exact h.moment (le_of_lt hp) hσ

end Speed

end PMix.Fixed
