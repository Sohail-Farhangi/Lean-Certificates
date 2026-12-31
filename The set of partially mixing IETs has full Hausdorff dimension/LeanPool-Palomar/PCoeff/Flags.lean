module

public import PCoeff.SignedCuts

/-! # Two nonnegative flag coordinates for every label -/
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


def up (p : Rows (Fin k)) (x : Fin k → ℝ) (i : Fin k) := position p.top x i
def dn (p : Rows (Fin k)) (x : Fin k → ℝ) (i : Fin k) := -position p.bottom x i
def height (p : Rows (Fin k)) (x : Fin k → ℝ) : Fin k → ℝ := up p x + dn p x

def cone (p : Rows (Fin k)) : Set (Fin k → ℝ) :=
  {x | (∀ i, 0 ≤ up p x i) ∧ (∀ i, 0 ≤ dn p x i)}

theorem height_eq (p : Rows (Fin k)) (x : Fin k → ℝ) (i : Fin k) :
    height p x i = up p x i + dn p x i := rfl

theorem height_nn (hx : x ∈ cone p) (i : Fin k) : 0 ≤ height p x i :=
  add_nonneg (hx.1 i) (hx.2 i)

theorem height_jump (p : Rows (Fin k)) (x : Fin k → ℝ) : height p x = - p.jump x := by
  ext i
  simp only [height_eq,up,dn,Pi.neg_apply,Rows.jump]
  ring

theorem height_step (h : Cuts p q e x y) :
    height q y = height p x ᵥ* e.matrix ℝ := by
  rw [height_jump,height_jump,h.jump,neg_vecMul]

theorem height_walk (h : Walk p l q) (hp : p.Valid) (y : Fin k → ℝ) :
    height q y = height p (product ℝ l *ᵥ y) ᵥ* product ℝ l := by
  induction h with
  | nil => simp [product]
  | @cons p r q e l he _ ih =>
    rw [ih (he.valid hp),height_step (signed he hp _),vecMul_vecMul]
    simp only [product,List.map_cons,List.prod_cons,mulVec_mulVec]


end Suspend

end PMix.Fixed
