module
public import Covers.Conditional
public import Covers.Variance

/-! One-bit uncertainty and the covariance with the question posed at a given rank. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}

def risk (k t : ℕ) (x : D.X) := uncertainty ((profile t x).mass (bit k true))
def corr (k t : ℕ) (x : D.X) :=
  (profile (t+1) x).cov (bit k true) (Answer.question t)

theorem risk_cont (k t : ℕ) : Continuous (risk (D:=D) k t) :=
  let h := (Law.eval (bit k true)).comp (profile_cont (D:=D) t)
  h.mul (continuous_const.sub h)

theorem corr_cont (k t : ℕ) : Continuous (corr (D:=D) k t) :=
  ((Law.eval _).sub ((Law.eval _).mul (Law.eval _))).comp (profile_cont (t+1))

theorem risk_bound (k t : ℕ) (x : D.X) : risk k t x ∈ Icc (0:ℝ) 1 := by
  have ⟨h1,h2⟩ := (profile t x).bound (bit k true)
  exact ⟨mul_nonneg h1 (sub_nonneg.mpr h2),
    (mul_le_of_le_one_right h1 (sub_le_self _ h1)).trans h2⟩

theorem corr_same {k t : ℕ} (h : ask t = k) : corr (D:=D) k t = risk k (t+1) := by
  subst k
  funext x
  exact (profile (t+1) x).cov_sq (bit _ true)

theorem point_mean {n t : ℕ} (ht : n ≤ t) {x : D.X} (hx : x ∈ calm D n) (k : ℕ) :
    risk k t x + risk k t (changeAt D t 3 (root 2) x) +
    risk k t (changeAt D t 3 (root 4) x) +
    risk k t (changeAt D t 3 (root 2+root 4) x) =
    4*risk k (t+1) x - 2*(corr k t x)^2 := by
  unfold risk
  rw [update_profile ht hx, changed_profile ht _ hx, changed_profile ht _ hx,
    changed_profile ht _ hx,add_assoc (root 2)]
  exact rotation_mean (D.base x t 3) ((profile (t+1) x).mass (bit k true)) (corr k t x)

end Katznelson.Eleven.Tempo
end
