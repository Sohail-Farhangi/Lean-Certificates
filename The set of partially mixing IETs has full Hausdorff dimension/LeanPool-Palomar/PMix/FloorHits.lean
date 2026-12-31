module

public import PMix.HitClock

/-! # From aligned tower floors at each fixed depth to attainable mass

We do not move to a deeper level as the time increases: convergence for
each fixed depth suffices.  The selected source sets need only be controlled
modulo null sets and their limiting mass need not converge uniformly in depth.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix
namespace PMix

variable {T : ℝ → ℝ} {q : ℕ → ℕ} {a : ℝ} {δ : ℕ → ℝ}

/-- A family of good source sets at shrinking scales. -/
theorem AttainsNear.of_source (hq : Tendsto q atTop atTop)
    (hδ : Tendsto δ atTop (𝓝 0)) (E : ℕ → Set ℝ)
    (hmass : a ≤ liminf (fun j ↦ μ.real (E j)) atTop)
    (hclose : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, x ∈ E j → dist (T^[q j] x) x ≤ δ j) :
    AttainsNear T a := by
  intro b hb e he N
  have hs := eventually_lt_of_lt_liminf (hb.trans_le hmass)
    (isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) (.of_forall fun _ ↦ measureReal_nonneg))
  obtain ⟨j, hj, hd, hm, hc⟩ :=
    ((hq.eventually_ge_atTop N).and ((hδ.eventually (gt_mem_nhds he)).and (hs.and hclose))).exists
  refine ⟨q j, hj, hm.trans_le (ENNReal.toReal_mono (measure_ne_top μ _) ?_)⟩
  apply measure_mono_ae
  filter_upwards [hc] with x hx
  exact fun h ↦ (hx h).trans hd.le

theorem AttainsNear.of_limit {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 a))
    (h : ∀ d, AttainsNear T (r d)) : AttainsNear T a := by
  intro b hb
  obtain ⟨d, hd⟩ := (hr.eventually (lt_mem_nhds hb)).exists
  exact h d b hd

theorem AttainsNear.nonpos (T : ℝ → ℝ) (ha : a ≤ 0) : AttainsNear T a :=
  fun _ hb _ _ N ↦ ⟨N, le_rfl, (hb.trans_le ha).trans_le measureReal_nonneg⟩

namespace Clock
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Data for one fixed depth. The label determines the *same* list of floor
intervals on each side of the comparison, but possibly different floor numbers.
The count is constrained by the limiting row, not by an approximate equality
of integer heights. -/
theorem attain_at_depth
    {M N : Matrix ι ι ℤ} {r r' : ι → ℝ} {s t : ℝ} {v : ι → ℤ}
    (hi : Function.Injective (read r)) (hv : read r v = t)
    (hinv : M * N = 1) (hs : s ≠ 0)
    (hrow : r' ᵥ* M.map (Int.cast : ℤ → ℝ) = s • r)
    {h u : ℕ → ι → ℤ} (hesc : Tendsto (fun j ↦ h j ⬝ᵥ v) atTop atTop)
    (hh : ∀ᶠ j in atTop, u j ᵥ* M = h j)
    (hδ : Tendsto δ atTop (𝓝 0)) (E : ℕ → Set ℝ)
    (hmass : a ≤ liminf (fun j ↦ μ.real (E j)) atTop)
    (hfloor : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, x ∈ E j →
      ∃ (C : ι → ℤ) (l m : ℤ) (base : ℤ → ℝ),
        read r' C = s * t ∧ m - l = (h j ⬝ᵥ v) - (u j ⬝ᵥ C) ∧
        x ∈ Ico (base l) (base l + δ j) ∧
        T^[(h j ⬝ᵥ v).toNat] x ∈ Ico (base m) (base m + δ j)) :
    AttainsNear T a := by
  apply AttainsNear.of_source (toNat_escapes hesc) hδ E hmass
  filter_upwards [hh, hfloor] with j hprod hf
  filter_upwards [hf] with x hx
  intro hE
  obtain ⟨C,l,m,base,hC,hd,hl,hm⟩ := hx hE
  rw [synchronize_time hinv hs hrow hi hv hC hprod, sub_self] at hd
  rw [sub_eq_zero.mp hd] at hm
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith only [hl.1, hl.2, hm.1, hm.2]

end Clock
end PMix
