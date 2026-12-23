module
public import Witness.Circle
public import Mathlib.Topology.Baire.Lemmas
/-! Multiplication by a large integer hits an arbitrary target exactly
after a small perturbation of the two angles. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

theorem adjust (x y : C1) {q : ℕ} (hq : 0 < q) :
    ∃ u : C1, q • u = y ∧ dist u x ≤ 1/(q:ℝ) := by
  let a := rep (y - q • x)
  refine ⟨x + wrap (a/q),?_,?_⟩
  · rw [smul_add,← wrap_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne')]
    rw [show wrap a = y - q • x from rep_wrap _]
    abel
  · rw [dist_eq_norm,add_sub_cancel_left]
    apply (wrap_le _).trans
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    unfold a
    rw [rep_norm]
    exact (half_bound _).trans (by norm_num)

theorem grid_hits (P : ℕ → ℕ) (hp : Tendsto P atTop atTop)
    (y : Square) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (k : ℕ) :
    ∀ᶠ x in residual Square, ∃ i ≥ k, dist (P i • x) y < r i := by
  apply residual_of_dense_open
  · refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x ⟨i,hi,hx⟩
    refine ⟨(fun z : Square => P i • z) ⁻¹' ball y (r i),?_,isOpen_ball.preimage
      (continuous_const_smul _),hx⟩
    exact fun z hz => ⟨i,hi,hz⟩
  · apply Metric.dense_iff.mpr
    intro x δ hd
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
    obtain ⟨i,hi,hu⟩ := ((eventually_ge_atTop k).and
      (hp.eventually (eventually_ge_atTop (n+1)))).exists
    have hq : 0 < P i := by omega
    have hlt : 1/(P i : ℝ) < δ := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu)) hn
    obtain ⟨a,ha,ha'⟩ := adjust x.1 y.1 hq
    obtain ⟨b,hb,hb'⟩ := adjust x.2 y.2 hq
    refine ⟨(a,b),?_,i,hi,?_⟩
    · rw [mem_ball,Prod.dist_eq]
      exact (max_le ha' hb').trans_lt hlt
    · rw [show P i • (a,b) = y from Prod.ext ha hb,dist_self]
      exact hr _
end Witness.Torus
