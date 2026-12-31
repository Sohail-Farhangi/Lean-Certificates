module

public import PMix.RowHit
public import PMix.RowRay

/-! # Simultaneous convergence of all normalized rows on one subsequence -/
@[expose] public section
noncomputable section
open Matrix PMix.SectionMap PMix.Tree Filter Topology
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {M : Square k}

theorem axis_simple (i : Fin k) : axis i ∈ simplex k := by
  refine ⟨?_,total_single i⟩
  intro j
  simp only [axis, Pi.single_apply]
  split <;> norm_num

theorem axis_row (M : Square k) (i : Fin k) : axis i ᵥ* M = M.row i :=
  funext fun _ ↦ axis_dot _ i

theorem Admissible.collapse (h : Admissible δ M) (hd : 0 < δ)
    (hr : ∀ x, (∀ i, 0 ≤ x i) → Spread (x ᵥ* M) δ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ n : ℕ, ∀ x ∈ simplex k, ∀ y ∈ simplex k,
      dist (ray (M^(n+1)) x) (ray (M^(n+1)) y) ≤ (1-c)^n * (δ⁻¹ * δ⁻¹) := by
  have hp (i j) : 0 < Mᵀ i j := by
    have he := hr _ (axis_simple j).1 i
    rw [axis_row] at he
    exact (mul_pos hd (zero_lt_one.trans_le (h.grows j))).trans_le he
  obtain ⟨c,hc,hl,ha⟩ := Branches.exists_row_ratio _ hp
  refine ⟨c,hc,hl,?_⟩
  have hs := sub_pos.mpr hl
  intro n x hx y hy
  refine Close.dist ?_ (by positivity) ((h.power _).ray_mem hx) ((h.power _).ray_mem hy)
  induction n with
  | zero =>
    rw [pow_one,pow_zero,one_mul]
    exact close_of_floor (h.ray_mem hx) (h.ray_mem hy) hd
      (h.ray_floor hx (hr _ hx.1)) (h.ray_floor hy (hr _ hy.1))
  | succ n ih =>
    rw [pow_succ M,(h.power _).ray_mul hx,(h.power _).ray_mul hy,pow_succ' (1-c),mul_assoc]
    have ht := (h.power (n+1)).ray_mem hy
    exact ih.project (by positivity) hc.le hl.le ((h.power _).ray_mem hx) ht
      (fun i j ↦ (hp i j).le) (fun i ↦ zero_lt_one.trans_le (h.grows i))
      (overlap_of_row ht ha)


theorem Admissible.row_limit [NeZero k] (h : Admissible δ M) (hd : 0 < δ)
    (hr : ∀ x, (∀ i, 0 ≤ x i) → Spread (x ᵥ* M) δ) :
    ∃ x : Row k, (∀ i, 0 < x i) ∧ ∃ φ : ℕ → ℕ, ∀ y ∈ simplex k,
      Tendsto (fun n ↦ ray (M^(φ n+1)) y) atTop (𝓝 x) := by
  let a := axis (0 : Fin k)
  have ha : a ∈ simplex k := axis_simple _
  obtain ⟨x,_,φ,hφ,ht⟩ := (Rauzy.simplex_compact k).tendsto_subseq
    (fun n : ℕ ↦ (h.power (n+1)).ray_mem ha)
  refine ⟨x,?_,φ,?_⟩
  · intro i
    apply hd.trans_le
    refine ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp ht)
      (Eventually.of_forall fun n ↦ ?_)
    change δ ≤ ray (M ^ (φ n + 1)) a i
    rw [pow_succ,(h.power _).ray_mul ha]
    have hy := (h.power (φ n)).ray_mem ha
    exact h.ray_floor hy (hr _ hy.1) i
  intro y hy
  obtain ⟨c,hc,hl,he⟩ := h.collapse hd hr
  have ht' : Tendsto (fun n ↦ (1-c)^(φ n) * (δ⁻¹ * δ⁻¹)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_pos.mpr hl).le
      (show 1-c < 1 by linarith)).comp hφ.tendsto_atTop).mul_const (δ⁻¹ * δ⁻¹)
  rw [tendsto_iff_dist_tendsto_zero]
  have ht'' := ht'.add (tendsto_iff_dist_tendsto_zero.mp ht)
  rw [zero_add] at ht''
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (dist_triangle _ (ray (M^(φ n+1)) a) x).trans
      (add_le_add_left (he (φ n) y hy a ha) _)) ht''

end PMix.Wedge
