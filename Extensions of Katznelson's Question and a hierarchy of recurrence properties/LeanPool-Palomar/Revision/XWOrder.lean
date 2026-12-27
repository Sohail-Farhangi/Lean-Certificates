module
public import Revision.XWDifference
public import Revision.ADBasic

/-! Every additive image of the vector of polynomial times has finite difference degree; no independence hypothesis. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory

open Polynomial
variable {I H : Type} [AddCommGroup H]

def values (p : I → Polynomial ℤ) (n : ℤ) := fun i => (p i).eval n

theorem degree (p : I → Polynomial ℤ) (φ : (I → ℤ) →+ H) {d : ℕ}
    (h : ∀ i, (p i).natDegree ≤ d) : FiniteOrder d (φ ∘ values p) := by
  induction d generalizing p with
  | zero =>
    intro n
    apply congrArg φ
    funext i
    unfold values
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (h i)),eval_C,eval_C]
  | succ d ih =>
    intro t
    let q (i : I) := taylor t (p i) - p i
    have he : diff (φ ∘ values p) t = φ ∘ values q := by
      ext n
      simp only [diff,Function.comp_apply,← map_sub]
      apply congrArg φ
      ext i
      simp [q,values,taylor_eval]
    rw [he]
    exact ih _ (fun i => Degree.difference (h i) t)

theorem order [Fintype I] (p : I → Polynomial ℤ) (φ : (I → ℤ) →+ H) :
    ∃ d, FiniteOrder d (φ ∘ values p) :=
  ⟨Finset.univ.sup fun i => (p i).natDegree,degree p φ (fun i => Finset.le_sup (f:=fun i =>
    (p i).natDegree) (Finset.mem_univ i))⟩


end Katznelson.Lifting.Averaging.Phase
end
