module

public import PCoeff.DefectInsideBox
public import PCoeff.DefectBase

/-! # A rectangular test singles out the corner strips -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

variable (h : Room m x z d g) (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
namespace Room
include h Z


theorem across_box (hu : u ∈ base x) (hv : u-e ∈ base x)
    (hy : y ∈ Ico (-(4*g)) (4*g)) (hy' : y-b ∈ Ico (-(4*g)) (4*g)) :
    P u y ∉ clash W (-e) (-b) := by
  have h₁ := h.trace Z hy u hu _ hv
  have h₂ := h.trace Z hy' u hu _ hv
  rw [show u-e-u = -e by ring] at h₁ h₂
  intro hn
  apply hn
  rw [h₁,Z.up,Z.up,← sub_eq_add_neg,h₂]

theorem locate_box (he : e ∈ Ioc 0 d) (hb : b ∈ Ioc 0 d) (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (roof p z i))
    (hc : P (L p x i+u) y ∈ clash W (-e) (-b)) :
    i ≠ m.b ∧ u < e ∧ y ∈ Ico (L p z i) (L p z i+b) := by
  rcases lt_or_ge y b with ht|ht
  · have h₁ : L p x i + u ∈ base x :=
      piece_subset_base Z.valid.1 (fun j ↦ (Z.valid.2.2 j).1) Z.widths i
        ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩
    have h₂ : L p x i + u < e := by
      by_contra! hn
      have ht' := ht.trans_le (hb.2.trans h.small)
      exact h.across_box Z h₁ ⟨sub_nonneg.mpr hn,(sub_lt_self _ he.1).trans h₁.2⟩
        ⟨by linarith only [h.good,hy.1],by linarith only [h.good,ht']⟩
        ⟨by linarith only [h.good,hy.1,hb.2,h.small],by linarith only [h.good,ht',hb.1]⟩ hc
    have hi : i = m.a := by
      by_contra hn
      linarith only [h.left _ hn,h₂,he.2,hu.1]
    subst i
    have hz (w : Fin k → ℝ) : L p w m.a = 0 := by simp [L,m.axis.2.2.1,position]
    rw [hz,zero_add] at h₂
    rw [hz,zero_add]
    exact ⟨m.axis.2.1,h₂,hy.1,ht⟩
  have hi : u < e := lt_of_not_ge fun h' ↦ Z.inside_box he.1 hb.1 hu h' ⟨ht,hy.2⟩ hc
  have hh := Z.restrict_box he hb.1 (he.2.trans (h.wide _)) ⟨hu.1,hi⟩ ⟨ht,hy.2⟩ hc
  refine ⟨?_,hi,hh⟩
  intro heq
  subst i
  have hi' := hy.2
  rw [roof,show R p z m.b = 0 by simp [R,m.axis.2.2.2,position],sub_zero] at hi'
  exact hi'.not_ge hh.1

end Room

end Defect

end PMix.Fixed
