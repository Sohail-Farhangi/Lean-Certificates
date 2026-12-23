module
public import Witness.Wave
/-! A small resonant difference, with arbitrary prescribed precision
on an arbitrary fixed complex disk. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

namespace Wave
variable (w : Wave)

def atom (q : ℕ) : C(C1,ℝ) :=
  ⟨fun x => w.p (q • x),by fun_prop⟩

def cob (q : ℕ) (a : C1) (z : ℂ) : ℂ :=
  w.ext ((q:ℂ)*z + (rep (q • a):ℂ)) - w.ext ((q:ℂ)*z)

theorem cob_diff (q : ℕ) (a : C1) : Differentiable ℂ (w.cob q a) := by
  unfold cob
  have h := w.diff
  fun_prop

theorem cob_real (q : ℕ) (a : C1) (t : ℝ) :
    (w.cob q a t).re = w.atom q (wrap t + a) - w.atom q (wrap t) := by
  rw [cob,Complex.sub_re,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_add,w.agrees,w.agrees,map_add,wrap_mul,rep_wrap]
  change _ = w.p (q • (wrap t + a)) - w.p (q • wrap t)
  rw [smul_add]

theorem precision (q : ℕ) (R : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : C1, ‖q • a‖ < r → ∀ z : ℂ, ‖z‖ ≤ R → ‖w.cob q a z‖ < δ := by
  let F : ℂ × ℝ → ℂ := fun u => w.ext ((q:ℂ)*u.1 + u.2)
  have hc : Continuous F := w.diff.continuous.comp (by fun_prop :
    Continuous fun u : ℂ × ℝ => (q:ℂ)*u.1 + (u.2:ℂ))
  let K := closedBall (0:ℂ) R ×ˢ closedBall (0:ℝ) 1
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨r,hr,he⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc.continuousOn) δ hd
  refine ⟨r,hr,?_⟩
  intro a ha z hz
  have h : z ∈ closedBall (0:ℂ) R := by rwa [mem_closedBall,dist_zero_right]
  have h1 : (z,rep (q • a)) ∈ K := by
    refine ⟨h,?_⟩
    change rep _ ∈ closedBall (0:ℝ) 1
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,rep_norm]
    exact (half_bound _).trans (by norm_num)
  have h2 : (z,0) ∈ K := ⟨h,mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1)⟩
  have h3 : dist (z,rep (q • a)) (z,(0:ℝ)) < r := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨by simpa,by simpa [Real.norm_eq_abs,rep_norm]⟩
  have hb := he _ h1 _ h2 h3
  simpa only [F,cob,Complex.ofReal_zero,add_zero,dist_eq_norm] using hb
end Wave
end Witness.Torus
