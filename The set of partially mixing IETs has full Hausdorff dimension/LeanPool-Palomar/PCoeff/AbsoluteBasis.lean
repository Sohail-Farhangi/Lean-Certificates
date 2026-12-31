module

public import PCoeff.AbsoluteReduce

/-! # Coordinate frames for the absolute quotient -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}


structure Frame (p : Rows (Fin k)) where
  support : Finset (Fin k)
  pure : Independent p support
  full : Complete p support

namespace Frame
variable (B : Frame p)

theorem unique (hx : Within B.support x) (hy : Within B.support y)
    (he : height p x = height p y) : x = y := by
  apply sub_eq_zero.mp
  apply B.pure _ (fun i hi ↦ by simp [hx i hi,hy i hi])
  exact (map_sub (row p) x y).trans (sub_eq_zero.mpr he)

def proj : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun x := (B.full x).choose
  map_add' x y := by
    apply B.unique (B.full _).choose_spec.1 (fun i hi ↦ ?_)
    · change row p _ = row p (_+_)
      rw [map_add,(show row p _ = _ from (B.full x).choose_spec.2),
        (show row p _ = _ from (B.full y).choose_spec.2)]
      exact (B.full _).choose_spec.2.trans (map_add (row p) x y)
    simp [(B.full x).choose_spec.1 i hi,(B.full y).choose_spec.1 i hi]
  map_smul' t x := by
    apply B.unique (B.full _).choose_spec.1 (fun i hi ↦ ?_)
    · change row p _ = row p (t • _)
      rw [map_smul,(show row p _ = _ from (B.full x).choose_spec.2)]
      exact (B.full _).choose_spec.2.trans (map_smul (row p) t x)
    simp [(B.full x).choose_spec.1 i hi]

theorem within (x : Fin k → ℝ) : Within B.support (B.proj x) := (B.full x).choose_spec.1
theorem projects (x : Fin k → ℝ) : height p (B.proj x) = height p x := (B.full x).choose_spec.2

theorem fix (hx : Within B.support x) : B.proj x = x :=
  B.unique (B.within _) hx (B.projects x)

theorem same (he : height p x = height p y) : B.proj x = B.proj y :=
  B.unique (B.within _) (B.within _) ((B.projects x).trans (he.trans (B.projects y).symm))

end Frame

end Absolute

end PMix.Fixed
