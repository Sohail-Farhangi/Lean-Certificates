module

public import PCoeff.DefectApart
public import PCoeff.TourDistinct

/-! # From separation of all endpoint differences to the marked gap -/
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


theorem top_sum (m : Marks p) (x : Fin k → ℝ) : L p x m.b + x m.b = ∑ i, x i := by
  have hp := m.axis.1
  have hn := hp.1
  rw [m.axis.2.2.1,← List.cons_append] at hn
  have ht : m.b ∉ m.a::m.A := fun h ↦ hn.disjoint h List.mem_cons_self
  rw [← spanLen_full hp.1 (fun j ↦ (hp.2.2 j).1),L,m.axis.2.2.1,← List.cons_append,
    position_at _ _ ht,spanLen_append]
  simp [spanLen]

theorem Room.apart (h : Room m x z d g) (hh : Distinct p m.b x d) : Apart m x d := by
  have hx : ∀ i, 0 < x i := fun i ↦ h.pos.trans_le (h.wide _)
  have ho := m.order x hx
  have hn : m.r ≠ m.l := fun e ↦ (lt_irrefl _) (e ▸ ho)
  have h₁ : 0 < reach m x := sub_pos.mpr ho
  have H (i j) : |L p x i + reach m x - L p x j| < d → i = m.l ∧ j = m.r := by
    intro ht
    have he : diff p m.r m.l x - diff p j i x = L p x i + reach m x - L p x j := by
      change reach m x - (L p x j - L p x i) = _
      ring
    have he' := hh.2.2 m.r m.l j i hn (by rwa [he])
    exact ⟨he'.2.symm,he'.1.symm⟩
  refine ⟨?_,?_,H⟩
  · by_contra! ht
    have he := H m.r m.r (by
      rw [add_comm,add_sub_cancel_right,abs_of_pos h₁]; exact ht)
    exact hn he.1
  have ht := h.right_margin (m.axis.mid m.hr).2
  have hu : L p x m.b + d ≤ x m.b := hh.2.1
  unfold reach
  linarith only [ht,hu,top_sum m x,h.left m.l (m.axis.mid m.hl).1,h.pos]

end Defect

end PMix.Fixed
