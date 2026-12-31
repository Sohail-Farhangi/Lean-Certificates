module

public import PCoeff.LineageLink

/-! # Marked admissibility and rescaled suspension geometry -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
variable (U : Atlas n)


open PMix.Fixed
structure Admitted (U : Atlas n) (ω : ℕ → Fin U.m) (D : Settings U.mat) (δ : ℝ) where
  nonflat : ¬Fixed.Order.Flat U.ch.row
  reg : Fit D δ U.initialHeight ω
  X : U.states ω → Channeled.Spot U.ch
  mz : Measurable fun u ↦ (X u).z
  front : ∀ u, ∃ s : ℝ, 1 ≤ s ∧ u.val.1.1 = s • (X u).w
  rear : ∀ u, u.val.1.2 = Suspend.height U.ch.row (X u).z
  free : ∀ u, (X u).free
  step : ∀ u v, U.Link u.val v.val →
    (X u).z = U.mat u.val.2.2.1 *ᵥ ((u.val.2.1)⁻¹ • (X v).z)


variable {U} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}
namespace Admitted
variable (A : U.Admitted ω D δ)
include A in
theorem ratio (u : U.states ω) :
    0 < u.val.2.1 ∧ u.val.2.1 ≤ 2⁻¹ := by
  have ht := (U.box_compact δ D.B).isClosed.mem_of_mapClusterPt
    (show MapClusterPt u.val atTop (U.cell ω) from u.property)
    (Eventually.of_forall (U.in_box ω A.reg))
  exact ⟨(inv_pos.mpr (D.stretch u.val.2.2.1).pos).trans_le ht.2.1.1,ht.2.1.2⟩


include A in
theorem distinct (u : U.states ω) : Fixed.Order.Distinct U.ch.row U.ch.label.b u.val.1.1 U.ch.eps := by
  obtain ⟨s,hs,hu⟩ := A.front u
  rw [hu]
  have h := U.ch.zone.1 _ (A.X u).front
  have hp := U.ch.small
  have hs' := zero_lt_one.trans_le hs
  refine ⟨fun i ↦ (h.1 i).trans (le_mul_of_one_le_left (hp.le.trans (h.1 i)) hs),?_,?_⟩
  · rw [Suspend.up,position_smul,Pi.smul_apply,smul_eq_mul]
    have ht := mul_le_mul_of_nonneg_left h.2.1 hs'.le
    rw [mul_add,Suspend.up] at ht
    exact le_trans (add_le_add_right (le_mul_of_one_le_left hp.le hs) _) ht
  intro i j l r he ha
  apply h.2.2 i j l r he
  simp only [map_smul,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos hs'] at ha
  exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hs) ha

end Admitted

end Atlas

end PMix.Lineage
