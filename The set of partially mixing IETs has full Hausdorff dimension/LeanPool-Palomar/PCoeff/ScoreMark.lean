module

public import PCoeff.ScoreSlots
public import PCoeff.MosaicNoVisit
public import PCoeff.EdgeFinite

/-! # Nonzero short-word discrepancy functionals -/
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

variable {X Y E : Set (Space k)} {μ ν : Measure (Space k)} {ε V₀ : ℝ}


def mark (z : Space k) (l : List (Fin k)) : Space k →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ l.length * (z ⬝ᵥ Z.head x) - cost z l * period p I.b (Z.head x)
      map_add' := by
        intros
        simp only [head,mulVec_add,dotProduct_add,period,position_add]
        ring
      map_smul' := by
        intros
        simp only [head,mulVec_smul,dotProduct_smul,period,position_smul,RingHom.id_apply,
          smul_eq_mul]
        ring }

theorem mark_eq (z x : Space k) (l : List (Fin k)) :
    Z.mark z l x = l.length * (z ⬝ᵥ Z.head x) - cost z l * period p I.b (Z.head x) := rfl

include C in
theorem mark_ne (hz : Varied I.b z) {l : List (Fin k)} (hl : 0 < l.length) :
    Z.mark z l ≠ 0 := by
  obtain ⟨i,j,hi,hj,hij⟩ := hz.2
  intro he
  have hh (a) (ha : a ≠ I.b) : (l.length:ℝ) * z a = cost z l := by
    have h := Z.mark_eq z (undo A (atom a)) l
    rw [he,head,cancel C.left,dot_atom,period_probe I.axis ha,mul_one] at h
    exact sub_eq_zero.mp h.symm
  exact hij (mul_left_cancel₀ (show (l.length:ℝ) ≠ 0 by positivity)
    ((hh i hi).trans (hh j hj).symm))

end Bridge

end Mosaic

end PMix.Fixed
