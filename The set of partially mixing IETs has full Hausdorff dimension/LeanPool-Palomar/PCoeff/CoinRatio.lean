module

public import PCoeff.AbsoluteWide
public import PCoeff.CoinFlip

/-! # Uniform comparison of the rows of every reduced return matrix -/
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

open PMix.Fixed.Order PMix.Fixed.Return PMix.Marker
variable {a b : Fin k} {L R : List (Fin k)} {A J : List (Arrow (Fin k))} (C : Cut p A J)


include C in
theorem reverse_ratio (hl : B.Lit J) (hk : 4 ≤ B.dim) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ i : Gaps p A J, ∀ x y z,
      c * B.mat i z x ≤ B.mat i y x := by
  have : NeZero k := C.ne
  have : NeZero B.dim := ⟨by omega⟩
  let T := B.cut * product ℝ J
  let f (x : Fin B.dim × Fin B.dim × Fin k) := T x.1 x.2.2 / T x.2.1 x.2.2
  obtain ⟨d,_,hd⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have he : 0 < f d := div_pos (hl _ _) (hl _ _)
  refine ⟨_,lt_min he zero_lt_one,min_le_right _ _,?_⟩
  intro i x y z
  rw [B.mat_entry,B.mat_entry,Matrix.mul_assoc (B.cut * product ℝ J),
    Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  apply sum_le_sum
  intro r _
  rw [← mul_assoc]
  have hv : min (f d) 1 ≤ T y r / T z r :=
    (min_le_left _ _).trans (hd (y,z,r) (mem_univ _))
  apply mul_le_mul_of_nonneg_right ((le_div_iff₀ (hl z r)).mp hv)
  rw [Matrix.mul_apply]
  exact sum_nonneg fun j _ ↦ mul_nonneg
    (i.property.1.positiveColumns.nonneg _ _) (C.lp _ _).le

end Frame

end Absolute

end PMix.Fixed
