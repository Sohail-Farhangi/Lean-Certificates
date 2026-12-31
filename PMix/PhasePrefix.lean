module

public import PMix.PhaseVoice
public import PMix.SlideSync

/-! # The prefix count within a recoded return word -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

open MeasureTheory
namespace Return
variable (C : B.Rows) (D : T.Rows)


open PMix.Twist Period Filter
open scoped Classical Topology
variable {z w : Book (n+1)}


def prefixCount (c : ℝ) (p : D.Points) :=
  number B.r (c⁻¹ * D.ht p - C.ht (unwrap C D c p))

def prephase (c : ℝ) (z : Book (n+1)) (p : D.Points) := z (prefixCount C D c p)

omit [NeZero n] in
theorem span_coord (l : List (Fin (n+1))) (r : Fin (n+1) → ℝ) :
    ∃ a, coord r a = spanLen l r := by
  induction l with
  | nil => exact ⟨0,by simp [spanLen]⟩
  | cons i l ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨Pi.single i 1+a,?_⟩
    rw [map_add,Period.single,ha]
    simp [spanLen]

variable (F : Return B T c)
include F

theorem prefixTime (p : D.Points) :
    coord B.r (prefixCount C D c p) = c⁻¹ * D.ht p - C.ht (unwrap C D c p) := by
  obtain ⟨l,hl,hx,hr⟩ := F.path
  have hw : Widths l B.w (c • T.w) :=
    hl.width_iff.mpr ⟨fun i ↦ mul_pos F.pos (T.pos i),hx⟩
  have hs : c⁻¹ * D.ht p ∈ Ico 0 (spanLen (itinerary l (D.label p)) B.r) := by
    rw [word_height,← hr]
    exact ⟨mul_nonneg (inv_pos.mpr F.pos).le (D.ht_in p).1,
      mul_lt_mul_of_pos_left (D.ht_in p).2 (inv_pos.mpr F.pos)⟩
  obtain ⟨k,hk,hy⟩ := slice _ _ hs
  obtain ⟨_,hu⟩ := floor_read C D F.pos hl hw p rfl hk hy
  apply number_spec
  obtain ⟨a,ha⟩ := span_coord ((itinerary l (D.label p)).take k) B.r
  refine ⟨a,?_⟩
  change coord B.r a = _ - (C.read (unwrap C D c p)).2
  rw [hu,ha]
  simp

theorem prephase_valid (hz : Tuned z) : IsPhase (prephase C D c z) := by
  have hm : Measurable (prefixCount C D c) :=
    mnumber (r:=fun _ ↦ B.r) measurable_const
      ((measurable_const.mul D.mht).sub (C.mht.comp (borel C D c))) (fun _ ↦ B.indep)
      (fun p ↦ ⟨_,F.prefixTime C D p⟩)
  exact ⟨(measurable_of_countable _).comp hm, fun _ ↦ hz.unit _⟩

end Return
end PMix.Zip
