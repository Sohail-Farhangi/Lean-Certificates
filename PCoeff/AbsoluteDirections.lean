module

public import PCoeff.TourShear

/-! # Coordinate directions and transvections in the reduced space -/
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


def dir (i : Fin k) := B.cut *ᵥ axis i

theorem dir_idx (i : Fin B.dim) : B.dir (B.idx i) = axis i := by
  have he : axis (B.idx i) = B.inc *ᵥ axis i := by
    change axis (B.idx i) = B.inc *ᵥ Pi.single i 1
    rw [mulVec_single_one]
    funext j
    simp [axis,inc,Pi.single_apply]
  rw [dir,he,mulVec_mulVec,B.cut_inc,one_mulVec]

theorem dir_pair (hp : p.Valid) (i j : Fin k) :
    pair B.symp (B.dir i) (B.dir j) = form p i j := by
  rw [pair,dir,dir,Matrix.dotProduct_mulVec,← vecMul_transpose,vecMul_vecMul,vecMul_vecMul,
    ← Matrix.mul_assoc,B.factor_symp hp,dot_axis,axis,single_vecMul,one_smul,row_apply]

theorem bend_map (hp : p.Valid) (i : Fin k) (t : ℝ) :
    B.cut * bend (form p) (axis i) t = bend B.symp (B.dir i) t * B.cut := by
  have he : (B.dir i ᵥ* B.symp) ᵥ* B.cut = axis i ᵥ* form p := by
    rw [dir,← vecMul_transpose,vecMul_vecMul,vecMul_vecMul,← Matrix.mul_assoc,B.factor_symp hp]
  rw [bend,bend,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_smul,Matrix.smul_mul,mul_vecMulVec,vecMulVec_mul,he]
  rfl

end Frame

end Absolute

end PMix.Fixed
