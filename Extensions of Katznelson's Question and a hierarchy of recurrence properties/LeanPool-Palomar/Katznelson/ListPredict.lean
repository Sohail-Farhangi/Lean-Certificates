module
public import Katznelson.ListTrim

/-! The predictor uses any actual representative of a realized finite word and zero for unrealized words. There is no continuous selection of infinite profiles in this argument. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

variable {f : Stream V → ℝ} {B : ℝ}

open scoped Classical

def guess (f : Stream V → ℝ) (t : ℕ) (s : Fin t → Bool) :=
  if u : ∃ Z : Panel A t, Z.header P h = s then
    u.choose.panelMean P h f else 0

def predict (f : Stream V → ℝ) (t : ℕ) (p : Profile) := guess P h f t (key t p)

theorem predict_cont (f : Stream V → ℝ) (t : ℕ) : Continuous (predict P h f t) :=
  (continuous_of_discreteTopology (f:=guess P h f t)).comp
    (continuous_pi fun i => continuous_apply i.val)

theorem predict_bound (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B) (t : ℕ) (p : Profile) :
    |predict P h f t p| ≤ B := by
  unfold predict guess
  split
  · exact norm_bound P h _ hb
  simpa using hp

theorem predict_close (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B) :
    |U.panelMean P h f - guess P h f t (U.header P h)| ≤ err f B t := by
  have hu : ∃ Z : Panel A t, Z.header P h = U.header P h := ⟨U,rfl⟩
  rw [guess,dite_eq_left hu]
  exact U.discrepancy P h hf hb hp _ hu.choose_spec.symm

def residual (f : Stream V → ℝ) (t : ℕ) (x : Stream V) :=
  f x - predict P h f t (answer t x)

theorem residual_bound (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B) (t : ℕ) (x : Stream V) :
    |residual P h f t x| ≤ 2*B := by
  rw [residual,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb x) (predict_bound P h hb hp _ _))

end Panel

end Katznelson.Refresh
end
