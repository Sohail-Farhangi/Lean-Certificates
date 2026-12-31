module

public import PCoeff.AbsoluteReturn
public import PCoeff.AbsoluteCap

/-! # Loop pairs in the marked alphabet -/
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


include C

theorem embed (hp : p.Valid) (hc : Clean (A++J)) (hl : Walk p l p) :
    ∃ w : List (Gaps p A J), multiply B.mat w =
      B.down (product ℝ J) * B.down (product ℝ l) * B.down (product ℝ A) := by
  obtain ⟨w,hw⟩ := factor_marked C.left C.right (mark_len C) hc hl
  refine ⟨w,?_⟩
  rw [B.reduced C hp,hw,Rauzy.segment,product_append,
    B.down_mul (descends_walk hp (C.right.append hl)),product_append,
    B.down_mul (descends_walk hp C.right)]

theorem offers (h : Axis p a b L R) (hc : Clean (A++J)) :
    B.Offers (B.mat (A:=A) (J:=J)) (B.down (product ℝ J)) := by
  intro i
  obtain ⟨l,v,t,hl,hv,ht,he⟩ := h.ray i
  obtain ⟨u,hu⟩ := B.embed C h.1 hc hl
  obtain ⟨w,hw⟩ := B.embed C h.1 hc hv
  refine ⟨t,u,w,ht,?_⟩
  let M := B.down (product ℝ J)
  let X := M * bend B.symp (B.dir i) t * M⁻¹
  have hx : multiply B.mat u = X * multiply B.mat w := by
    rw [hu,hw,he,B.down_bend h.1]
    unfold X M
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ _ (B.down (product ℝ J)),Matrix.nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).mp (B.invert h.1 C.right)),Matrix.mul_one]
  rw [hx,Matrix.mul_assoc,Matrix.mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp (unit_word (B.mat_unit C h.1) w)),Matrix.mul_one]

end Frame

end Absolute

end PMix.Fixed
