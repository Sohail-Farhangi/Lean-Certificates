module

public import PCoeff.ScoreKernel

/-! # The fixed loss as a continuous bilinear form -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)

open Incidence


theorem mismatch_add (p : Rows (Fin k)) (o w i : Fin k) (x y : Space k) :
    mismatch p o w (x+y) i = mismatch p o w x i + mismatch p o w y i := by
  simp only [mismatch,← Finset.sum_add_distrib,Pi.add_apply]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

theorem mismatch_smul (p : Rows (Fin k)) (o w i : Fin k) (c : ℝ) (x : Space k) :
    mismatch p o w (c • x) i = c * mismatch p o w x i := by
  simp only [mismatch,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

def fee : Kernel k := bilinear Z.toll
  (by
    intros
    simp only [toll,head,mulVec_add,penalty,mismatch_add,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring)
  (by
    intros
    simp only [toll,head,mulVec_smul,penalty,mismatch_smul,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring)
  (by
    intros
    simp only [toll,suspended,map_add,penalty,Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring)
  (by
    intros
    simp only [toll,suspended,map_smul,penalty,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring)

end Bridge

end Mosaic

end PMix.Fixed
