module
public import Witness.Rotor
public import Witness.Repeat
public import Witness.HalfTurn
/-! Iterating the skew rotation; the same selected S as in the
measurable constructions yields convergence to the half-turn. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

theorem rotor_iterate (a b : C1) (g : C(C1,ℝ)) (n : ℕ) (p : Square) :
    advance (rotor a b g) n p =
      (p.1 + n • a, p.2 + (n • b + wrap (orbitSum g a n p.1))) := by
  induction n with
  | zero => simp [advance_zero, orbitSum]
  | succ n ih =>
    rw [advance_succ,rotor_step,ih]
    simp only [orbitSum,Finset.sum_range_succ,map_add,add_smul,one_smul]
    exact Prod.ext (add_assoc _ _ _) (by dsimp only; abel)

theorem H_distance (a b : C1) (g : C(C1,ℝ)) (n : ℕ) (p : Square) :
    dist (advance (rotor a b g) n p) (H p) = max ‖n • a‖
      ‖n • b + wrap (orbitSum g a n p.1) - half‖ := by
  rw [Prod.dist_eq,rotor_iterate,H]
  dsimp only
  rw [dist_self_add_left,dist_add_left,dist_eq_norm]



variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

def skewFunction (he : Summable e) : C(C1,ℝ) := ⟨D.phi,D.continuous he⟩

theorem H_pointwise (he : Summable e) (hp : ∀ j, 0 < P j)
    {p : Square} (h : ∀ᶠ j in atTop, p.1 ∈ D.E j) :
    Tendsto (fun n => advance (rotor a b (D.skewFunction he)) n p) (via (along T P))
      (𝓝 (H p)) := by
  have ht : Tendsto (fun j => 5*e j + remainder e j) atTop (𝓝 0) := by
    simpa using (he.tendsto_atTop_zero.const_mul 5).add (rem_limit he)
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  apply via_along
  filter_upwards [h,he.tendsto_atTop_zero.eventually (gt_mem_nhds hd),
    ht.eventually (gt_mem_nhds hd)] with j hj ha hb
  intro d hh
  rw [H_distance,max_lt_iff]
  exact ⟨((D.move j).horizontal d ((T j).small d hh).2).trans ha,
    (D.vertical he hp hh hj).trans hb⟩
end Score
end Witness.Torus
