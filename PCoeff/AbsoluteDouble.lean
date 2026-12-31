module

public import PCoeff.AbsoluteCap
public import PCoeff.AbsoluteDiag

/-! # A family of loops with a rank-two leading term -/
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


theorem double (h : Axis p a b L R) (hi : i ∈ L) (m : ℕ) :
    ∃ l, Walk p l p ∧ B.down (product ℝ l) =
      (1 + (m:ℝ) • slope B.symp (B.dir i) (B.diag a b)) * B.down (cap p b) := by
  obtain ⟨l,hl,he⟩ := h.interior_ray (h.mid hi).2 m
  obtain ⟨v,hv,hf⟩ := h.bot_ray m
  refine ⟨_,hl.append hv,?_⟩
  have ht : B.down (product ℝ v) = bend B.symp (B.dir a) m := by
    rw [hf,← Matrix.mul_one (bend (form p) _ _),B.down_bend h.1,B.down_one,Matrix.mul_one]
  have hz : pair B.symp (B.dir i) (B.diag a b) = 0 := by
    rw [reverse_pair (B.skew_symp h.1),B.diag_pair h hi,neg_zero]
  rw [product_append,B.down_mul (descends_walk h.1 hl),he,B.down_bend h.1,ht,
    Matrix.mul_assoc,bend_conjugate (B.cap_preserves h),B.cap_move h,← Matrix.mul_assoc,
    ← pencil hz]
  rfl

end Frame

end Absolute

end PMix.Fixed
