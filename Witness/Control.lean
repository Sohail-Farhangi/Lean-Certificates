module
public import Witness.Angles
public import Witness.Encode
public import Witness.Cob
/-! Uniform estimates for every selected direction of a word. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

theorem scaled_dist (n : ℕ) (x y : C1) :
    dist (n • x) (n • y) ≤ n * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← smul_sub]
  exact norm_nsmul_le

theorem scaled_small {u v : C1} {L d : ℕ} (hd : d < L) {δ : ℝ}
    (hu : dist u v < δ/L) : dist (d • u) (d • v) < δ := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  apply (scaled_dist _ _ _).trans_lt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd.le) dist_nonneg)
  exact (lt_div_iff₀' hL).mp hu

structure Control (T : Tile) (a b : C1) (q p : ℕ) (F : C(C1,ℝ)) (δ r : ℝ) : Prop where
  horizontal : ∀ d < T.len, ‖(p*d) • a‖ < δ
  vertical : ∀ d < T.len, ‖(p*d) • b‖ < δ
  transport : ∀ d < T.len, dist (q • ((p*d) • a)) (d • tick T.len) < r
  previous : ∀ d < T.len, ∀ x, |F (x+(p*d) • a) - F x| < δ

theorem control {P : ℕ → ℕ} {a b : C1} (hp : HitsBoxes P a b)
    (T : Tile) (F : C(C1,ℝ)) {δ r : ℝ} (hd : 0 < δ) (hr : 0 < r) :
    ∀ᶠ q : ℕ in atTop, ∀ k : ℕ, ∃ i ≥ k, Control T a b q (P i) F δ r := by
  obtain ⟨s,hs,hF⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) δ hd
  let l := (T.len:ℝ)
  let h := min δ s / l / 2
  have hl : 0 < l := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) T.bound)
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hh
  filter_upwards [eventually_ge_atTop (n+1)] with q hq
  have hqp : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  obtain ⟨v,hv,hv'⟩ := adjust 0 (tick T.len) (q := q) (by omega)
  have hlt : dist v 0 < h :=
    hv'.trans_lt ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq)).trans_lt hn)
  intro k
  obtain ⟨i,hi,h1,h2⟩ := hp k v 0 (min h (r/l/q)) (by positivity)
  have h3 : dist (P i • a) 0 < min δ s / l :=
    (dist_triangle _ v _).trans_lt
      ((add_lt_add (lt_min_iff.mp h1).1 hlt).trans_eq (add_halves _))
  have h4 (d) (hd : d < T.len) : ‖(P i*d) • a‖ < min δ s := by
    have hu := scaled_small hd (δ := min δ s) h3
    rwa [smul_zero,dist_zero_right,← mul_smul,mul_comm d] at hu
  refine ⟨i,hi,fun d hd => (lt_min_iff.mp (h4 d hd)).1,?_,?_,?_⟩
  · intro d hd
    have hb : dist (P i • b) 0 < min δ s / l :=
      (lt_min_iff.mp h2).1.trans (half_lt_self (by positivity))
    have hu := scaled_small hd (δ := min δ s) hb
    rw [smul_zero,dist_zero_right,← mul_smul,mul_comm d] at hu
    exact (lt_min_iff.mp hu).1
  · intro d hd
    rw [mul_comm (P i),mul_smul,smul_comm q d,← hv]
    apply scaled_small hd
    exact (scaled_dist _ _ _).trans_lt ((lt_div_iff₀' hqp).mp (lt_min_iff.mp h1).2)
  · intro d hd x
    rw [← Real.dist_eq]
    exact hF (by rw [dist_self_add_left]; exact (lt_min_iff.mp (h4 d hd)).2)
end Witness.Torus
