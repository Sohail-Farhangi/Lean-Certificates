module
public import Witness.TorusFlip
/-! The doubled transfer series converges in the circle almost everywhere. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

def doubleTerm (j : ℕ) (x : C1) := (2:ℕ) • wrap ((W j).w.atom (D.q j) x)
def theta (x : C1) := ∑' j, D.doubleTerm j x

theorem theta_meas : Measurable D.theta := by
  refine Measurable.tsum fun j => ?_
  exact (show Continuous (D.doubleTerm j) by unfold doubleTerm; fun_prop).measurable

theorem double_summable {r : ℝ} (he : Budget e r)
    (ha : ∀ i, Accurate (T i) (e i)) (hu : ∀ i, e i < 1) :
    ∀ᵐ x ∂m, Summable (fun j => D.doubleTerm j x) := by
  filter_upwards [(D.E_good ha he hu).2] with x hx
  apply Summable.of_norm_bounded_eventually (he.sum.mul_left 2)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hx] with j hj
  exact ((W j).doubles (D.q j • x) hj).le

theorem theta_step {r : ℝ} (he : Budget e r)
    (ha : ∀ i, Accurate (T i) (e i)) (hu : ∀ i, e i < 1) :
    ∀ᵐ x ∂m, D.theta (x+a) - D.theta x = (2:ℕ) • wrap (D.phi x) := by
  have hh := D.double_summable he ha hu
  filter_upwards [hh,(measurePreserving_add_right m a).quasiMeasurePreserving.ae hh] with x hx hy
  have ht := (((D.summable he.sum x).hasSum.map wrap continuous_wrap).nsmul 2).tsum_eq
  unfold theta phi
  rw [← hy.tsum_sub hx,← ht]
  apply tsum_congr
  intro i
  dsimp only [Function.comp_apply,doubleTerm,term]
  rw [map_sub,smul_sub]
end Score
end Witness.Torus
