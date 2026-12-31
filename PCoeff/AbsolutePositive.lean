module

public import PCoeff.AbsoluteReturn
public import PCoeff.AbsoluteFace
public import PMix.ReturnSpread

/-! # Uniform entry growth of reduced positive returns -/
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

namespace Frame
variable (B : Frame p)

open PMix.Wedge

open PMix.Fixed.Order
variable {a b : Fin k} {L R : List (Fin k)}

open PMix.Fixed.Return PMix.Marker
variable {A J : List (Arrow (Fin k))} (C : Cut p A J)


theorem mat_entry (u : Gaps p A J) (x y : Fin B.dim) :
    B.mat u x y = (B.cut * product ℝ J * product ℝ u.val * product ℝ A) x (B.idx y) := by
  let M := B.cut * product ℝ J * product ℝ u.val * product ℝ A
  have he : B.mat u = M * B.inc := by
    change B.cut * product ℝ (J ++ u.val ++ A) * B.inc = _
    rw [product_append,product_append,← Matrix.mul_assoc,← Matrix.mul_assoc]
  rw [he]
  exact B.inc_row (M.row x) y

include C

theorem mat_pos (hl : B.Lit J) (u : Gaps p A J) (x y : Fin B.dim) :
    0 < B.mat u x y := by
  have : NeZero k := C.ne
  rw [B.mat_entry,Matrix.mul_assoc,Matrix.mul_apply]
  apply sum_pos _ univ_nonempty
  intro j _
  exact mul_pos (hl x j) (u.property.1.product_pos (y:=fun t ↦ product ℝ A t (B.idx y))
    (fun t ↦ C.lp t _) j)

theorem mat_ge (hp : p.Valid) (hl : B.Lit J) (u : Gaps p A J) (x y : Fin B.dim) :
    1 ≤ B.mat u x y := by
  have h : Grid ((B.mat u).row x) := by
    rw [← Matrix.single_one_vecMul]
    apply (B.walk_lattice hp (segment_walk C.left C.right u.property.1) _).mpr
    exact ⟨Pi.single x 1,by ext j; simp [integerRow,Pi.single_apply]⟩
  obtain ⟨v,hv⟩ := h
  have he : B.mat u x y = (v y : ℝ) := congrFun hv y
  have ht := B.mat_pos C hl u x y
  rw [he] at ht ⊢
  have hh : 0 < v y := by exact_mod_cast ht
  exact_mod_cast (show (1:ℤ) ≤ v y from hh)

end Frame

end Absolute

end PMix.Fixed
