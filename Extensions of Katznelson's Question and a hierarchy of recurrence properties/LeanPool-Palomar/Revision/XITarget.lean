module
public import Revision.XIReconstruct
public import Revision.XISymmetry

/-! Insert one polynomial and all its permutations in the rows with no external differentiation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} [Fintype I] [Fintype E] {g : R} {w : I → ℕ} {q : E → I → R}

def off (I : Type) : I → Bool := fun _ => false
open scoped Classical in
def target (p : M I) (r : Rows I) : M I :=
  if r.2 = off I then rename r.1.symm p else 0

omit [Fintype I] in
theorem eval_atX (x : I → ℚ) (i : I) (f : R) :
    eval x (atX i f) = f.eval (x i) := by
  simp [atX,map_evalQ,Polynomial.coe_aeval_eq_eval]

theorem target_dvd (g : R) (n : ℕ) {p : M I} (hp : denom g I ^ n ∣ p)
    (r : Rows I) : denom g I ^ n ∣ target p r := by
  unfold target
  split
  · have h := map_dvd (rename r.1.symm) hp
    rwa [map_pow,rename_denom] at h
  · exact dvd_zero _

theorem at_pure (w : I → ℕ) (f : R) (a : I → R) (x : I → ℚ) (e : Equiv.Perm I) :
    eval x (rename e.symm (act w f (purePoly a))) =
      ∏ i, ordinary (w (e i)) (a (e i)) false (f.eval (x i))
        ((Polynomial.derivative f).eval (x i)) := by
  rw [rename_eval,act_def]
  simp only [multiplier,purePoly,map_mul,map_prod,plug_atX,map_pow,eval_atX,
    ← Finset.prod_mul_distrib]
  symm
  apply Fintype.prod_equiv e
  intro i
  simp [ordinary,Polynomial.coe_aeval_eq_eval,Polynomial.eval_comp]


end Katznelson.Substitutions
end
