module

public import PCoeff.KernelFlags

/-! # The peripheral transport depends only on the two endpoints -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


theorem Standard.ker_loop (hp : Standard p) (h : Walk p l p) (hy : height p y = 0) :
    product ℝ l *ᵥ y = y := by
  funext i
  rcases hp.recover i with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj (product ℝ l *ᵥ y),hj y,(ker_flag h hp.1 hy i).1,(ker_flag h hp.1 hy j).1]
  rw [hj (product ℝ l *ᵥ y),hj y,(ker_flag h hp.1 hy i).2,(ker_flag h hp.1 hy j).2]

theorem Standard.ker_path (hp : Standard p) (h : Walk q l p) (g : Walk p v q)
    (hy : height p y = 0) : product ℝ l *ᵥ y = undo v y := by
  have hh := hp.ker_loop (g.append h) hy
  rw [product_append,← mulVec_mulVec] at hh
  exact (cancel' g _).symm.trans (congrArg (undo v) hh)

end Suspend

end PMix.Fixed
