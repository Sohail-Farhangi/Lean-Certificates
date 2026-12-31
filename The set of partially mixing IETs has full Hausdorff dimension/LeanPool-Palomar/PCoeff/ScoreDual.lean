module

public import PCoeff.IncidenceTriple

/-! # A reduced triangular criterion for three directions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}


theorem triple_of_probes {a b e : Space k}
    (hu : B x e ≠ 0) (ha : B a e = 0) (hb : B b e = 0)
    (hav : B a v ≠ 0) (hbv : B b v = 0) (hbw : B b w ≠ 0) : Triple B x := by
  let l := fun z : Space k ↦ (B x e) • z - B x z • e
  have ht (z) : B x (l z) = 0 := by simp only [l,map_sub,map_smul,smul_eq_mul]; ring
  refine ⟨e,l v,l w,hu,ht _,ht _,a,b,?_,?_,?_⟩
  · change B a (l v) ≠ 0
    simp only [l,map_sub,map_smul,smul_eq_mul,ha,mul_zero,sub_zero]
    exact mul_ne_zero hu hav
  · change B b (l v) = 0
    simp [l,hb,hbv]
  · change B b (l w) ≠ 0
    simp only [l,map_sub,map_smul,smul_eq_mul,hb,mul_zero,sub_zero]
    exact mul_ne_zero hu hbw

end Incidence

end PMix.Fixed
