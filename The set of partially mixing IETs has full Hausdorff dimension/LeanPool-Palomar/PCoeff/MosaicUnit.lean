module

public import PCoeff.MosaicFirstWins
public import PCoeff.MosaicBest

/-! # A unit entry rules out any interior marker -/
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


theorem Promote.other_entry (H : Promote p w i U l) (hj : j ≠ i) (hj' : j ≠ w) (x : Space k) :
    (product ℝ l *ᵥ x) j = x j := by
  obtain ⟨_,_,_,_,ha,hb,hc,rfl⟩ := H
  simp only [product_append,← mulVec_mulVec,ha.other hj',hb.other hj,hc.other hj']

theorem Buffer.other_entry (H : Buffer p w U l) (hj : j ∉ U) (hj' : j ≠ w) (x : Space k) :
    (product ℝ l *ᵥ x) j = x j := by
  induction H generalizing x with
  | nil => simp [product]
  | next h _ ih =>
    simp only [List.mem_cons,not_or] at hj
    rw [product_append,← mulVec_mulVec,ih hj.2,h.other_entry hj.1 hj']

theorem Buffer.unit_entry (H : Buffer p w (o::U) l) (h : Axis p o w U V) :
    (product ℝ l *ᵥ atom w) o = 1 := by
  cases H with
  | next h₁ h₂ =>
    have ho : o ∉ U := fun hn ↦ (h.mid hn).1 rfl
    rw [product_append,← mulVec_mulVec,h₂.other_entry ho h.2.1]
    obtain ⟨_,_,_,_,ha,hb,hc,rfl⟩ := h₁
    obtain ⟨A,hn,hw,rfl⟩ := hc.run
    simp only [product_append,← mulVec_mulVec,ha.other h.2.1,run_apply _ hw,coef hn,
      ite_eq_right hw,zero_smul,add_zero,hb.column]
    simp [atom,h.2.1]

end Mosaic

end PMix.Fixed
