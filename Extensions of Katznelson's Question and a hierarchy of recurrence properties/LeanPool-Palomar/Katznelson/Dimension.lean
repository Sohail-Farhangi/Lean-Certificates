module
public import Katznelson.OddZero

@[expose] public section
noncomputable section
namespace Katznelson.Cubical
open Finset Hamming

/-- We only need the easy direction of invariance of dimension:
an injection defined on an open set cannot lower dimension. -/
theorem local_dimension {n r : ℕ} {f : (Fin n → ℝ) → Fin r → ℝ}
    {U : Set (Fin n → ℝ)} (h : IsOpen U) (hne : U.Nonempty)
    (hc : ContinuousOn f U) (hi : Set.InjOn f U) : n ≤ r := by
  by_contra! hnr
  obtain ⟨u,hu⟩ := hne
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp h u hu
  let g (x : Space r) (j : Fin n) := u j + δ / 2 *
    (if hj : j.val < r+1 then x ⟨j.val,hj⟩ else 0)
  have cg : Continuous g := by
    refine continuous_pi fun j => ?_
    unfold g
    split <;> fun_prop
  have mg (x : Space r) (hx : x ∈ Metric.sphere (0:Space r) 1) : g x ∈ U := by
    apply hd
    rw [Metric.mem_ball,dist_pi_lt_iff hδ]
    rw [Metric.mem_sphere,dist_zero_right] at hx
    intro j
    simp only [Real.dist_eq,g,add_sub_cancel_left,abs_mul,abs_of_pos (half_pos hδ)]
    split
    · next hj =>
      have hq := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx.le ⟨j.val,hj⟩
      rw [Real.norm_eq_abs] at hq
      nlinarith
    simp [hδ]
  have mn (x : Space r) (hx : x ∈ Metric.sphere (0:Space r) 1) :
      -x ∈ Metric.sphere (0:Space r) 1 := by simpa [Metric.mem_sphere] using hx
  obtain ⟨x,hx,he⟩ := odd_zero (r := r) (fun x => f (g x) - f (g (-x)))
    (fun x => by simp) ((hc.comp cg.continuousOn mg).sub
      (hc.comp (cg.comp continuous_neg).continuousOn fun x hx => mg _ (mn x hx)))
  have eq := hi (mg _ hx) (mg _ (mn _ hx)) (sub_eq_zero.mp he)
  have ex : x = 0 := by
    funext j
    have hj := congrFun eq ⟨j.val,by omega⟩
    simp [g, Nat.le_of_lt_succ j.isLt] at hj
    have he' : δ / 2 * x j = 0 := by linarith
    exact (mul_eq_zero.mp he').resolve_left (half_pos hδ).ne'
  simp [ex] at hx

end Katznelson.Cubical
end
