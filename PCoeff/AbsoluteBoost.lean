module

public import PCoeff.AbsoluteDouble
public import PCoeff.AbsoluteRatios

/-! # Expansion in the reduced marked alphabet -/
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

theorem expansion (h : Axis p a b L R) (hne : L ≠ R) (hc : Clean (A++J)) :
    Boosts (B.mat (A:=A) (J:=J)) := by
  obtain ⟨i,hi,j,hj,ht⟩ := h.inner_pair hne
  let N := slope B.symp (B.dir i) (B.diag a b)
  have hu := B.invert h.1 C.right
  have hs := (B.offers C h hc).separating hu (B.mat_unit C h.1) h
  have hf : IsUnit (B.down (cap p b)) := by
    obtain ⟨l,hl,he⟩ := down_cap h
    rw [← he]
    exact B.invert h.1 hl
  let T := B.down (product ℝ J)
  let P (_ : Unit) := B.down (cap p b) * B.down (product ℝ A)
  apply affine_pair (M:=T) (N:=T * N) (i:=B.dir j) (j:=B.dir a) (P:=P)
    hs (B.mat_unit C h.1) (fun _ ↦ hf.mul (B.invert h.1 C.left))
  · rw [← mulVec_mulVec,← mulVec_mulVec]
    exact cross_col_ne hu (B.slope_ne h hj ht)
  intro m
  obtain ⟨l,hl,he⟩ := B.double h hi m
  obtain ⟨w,hw⟩ := B.embed C h.1 hc hl
  refine ⟨(),w,?_⟩
  rw [hw,he]
  unfold P T N
  simp only [← Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]

end Frame

end Absolute

end PMix.Fixed
