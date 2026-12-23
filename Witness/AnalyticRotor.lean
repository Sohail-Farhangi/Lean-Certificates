module
public import Witness.Minimal
/-! Global real analytic lifts for the skew rotation and its inverse. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def liftForward (a b : C1) (g : C(C1,ℝ)) (p : Cover) : Cover :=
  (p.1+rep a,p.2+rep b+g (wrap p.1))
def liftBack (a b : C1) (g : C(C1,ℝ)) (p : Cover) : Cover :=
  (p.1-rep a,p.2-rep b-g (wrap (p.1-rep a)))

variable (a b : C1) {g : C(C1,ℝ)}
theorem projected (g : C(C1,ℝ)) (x) :
    project (liftForward a b g x) = (rotor a b g).act step (project x) := by
  simp only [project,liftForward,map_add,rep_wrap,rotor_step]

theorem projected_back (g : C(C1,ℝ)) (x) :
    project (liftBack a b g x) = (rotor a b g).act step⁻¹ (project x) := by
  have ht : liftForward a b g (liftBack a b g x) = x := by
    simp only [liftForward,liftBack,sub_add_cancel]
    exact Prod.ext rfl (by dsimp only; abel)
  have he := projected a b g (liftBack a b g x)
  rw [ht] at he
  rw [he,undo]

theorem analytic_diffeo (hg : ∀ t : ℝ, AnalyticAt ℝ (fun t => g (wrap t)) t) :
    AnalyticDiffeomorphism (rotor a b g) := by
  have hu : Continuous (generator (rotor a b g)).toEquiv := rotor_continuous _ _ _
  refine ⟨⟨hu.homeoOfEquivCompactToT2,rfl,rfl⟩,⟨liftForward a b g,?_,projected _ _ _⟩,
    ⟨liftBack a b g,?_,projected_back _ _ _⟩⟩
  · intro x
    have hh := (hg x.1).comp (analyticAt_fst (p := x) (𝕜 := ℝ))
    exact (analyticAt_fst.add (analyticAt_const (v := rep a))).prod
      ((analyticAt_snd.add (analyticAt_const (v := rep b))).add hh)
  · intro x
    have h1 : AnalyticAt ℝ (fun p : Cover => p.1-rep a) x :=
      analyticAt_fst.sub (analyticAt_const (v := rep a))
    exact h1.prod ((analyticAt_snd.sub (analyticAt_const (v := rep b))).sub ((hg _).comp h1))
end Witness.Torus
