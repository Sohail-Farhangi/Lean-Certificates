module
public import Witness.Circle
public import Witness.Assembly
/-! Closed subarcs encoding a finite binary word. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def tick (L : ℕ) := wrap (1/(L:ℝ))

theorem tick_le (L : ℕ) : ‖tick L‖ ≤ 1/(L:ℝ) :=
  (wrap_le _).trans (le_of_eq (abs_of_nonneg (by positivity)))

theorem tick_lower {L i : ℕ} (hi : 0 < i) (hu : i < L) : 1/(L:ℝ) ≤ ‖i • tick L‖ := by
  rw [tick,← wrap_mul,mul_one_div]
  have e := AddCircle.norm_div_natCast (p := (1:ℝ)) (m := i) (n := L)
  rw [mul_one,one_mul,Nat.mod_eq_of_lt hu] at e
  refine le_trans ?_ e.ge
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show 1 ≤ min i (L-i) by omega)

theorem separated {L i j : ℕ} (hi : i < L) (hj : j < L) (h : i ≠ j) :
    1/(L:ℝ) ≤ dist (i • tick L) (j • tick L) := by
  have sub {m n : ℕ} (he : n ≤ m) :
      (m-n) • tick L = m • tick L - n • tick L := by
    rw [eq_sub_iff_add_eq,← add_smul,Nat.sub_add_cancel he]
  rcases lt_or_gt_of_ne h with h|h
  · rw [dist_comm,dist_eq_norm,← sub h.le]
    exact tick_lower (by omega) (by omega)
  · rw [dist_eq_norm,← sub h.le]
    exact tick_lower (by omega) (by omega)

def arc (L : ℕ) (e : ℝ) (i : ℕ) :=
  closedBall (i • tick L) ((1-e)/L/2)

theorem on_arc {L i : ℕ} {e : ℝ} {x : C1} (h : x ∈ arc L e i) (d : ℕ) :
    x + d • tick L ∈ arc L e (i+d) := by
  unfold arc
  rwa [mem_closedBall,add_smul,dist_add_right]
  
theorem arcs_disjoint {L i j : ℕ} (hi : i < L) (hj : j < L) (h : i ≠ j)
    {e : ℝ} (he : 0 < e) : Disjoint (arc L e i) (arc L e j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rw [arc,mem_closedBall,dist_comm] at hx
  rw [arc,mem_closedBall] at hy
  have h0 : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh := (separated hi hj h).trans (dist_triangle _ x _)
  have hlt : (1-e)/L < 1/(L:ℝ) := div_lt_div_of_pos_right (by linarith) h0
  linarith

theorem arc_mass {L : ℕ} (hL : 0 < L) {e : ℝ} (he : 0 < e) (hu : e ≤ 1)
    (i : ℕ) : m.real (arc L e i) = (1-e)/L := by
  have h : (1-e)/L ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (L:ℝ)),one_mul]
    linarith [show (1:ℝ) ≤ L by exact_mod_cast (show 1 ≤ L from hL)]
  rw [arc,measureReal_def,AddCircle.volume_closedBall,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    min_eq_right h,ENNReal.toReal_ofReal (by exact div_nonneg (by linarith) (by positivity))]
end Witness.Torus
