module

public import PMix.SlideFloor
public import PMix.SlideLayer

/-! # Horizontal positions on a recoded level -/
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


variable {l : List (Arrow (Fin (n+1)))}
    {i : Fin (n+1)} {k : ℕ}

variable (F : Return B T c)
include F

theorem synchronized {p q : D.Points} (hlb : D.label p = D.label q)
    (ht : D.ht p = D.ht q) :
    C.label (unwrap C D c p) = C.label (unwrap C D c q) ∧
    C.ht (unwrap C D c p) = C.ht (unwrap C D c q) ∧
    (C.read (unwrap C D c p)).1 - (C.read (unwrap C D c q)).1 =
      c*((D.read p).1-(D.read q).1) := by
  obtain ⟨l,hl,hx,hr⟩ := F.path
  have hw : Widths l B.w (c • T.w) :=
    hl.width_iff.mpr ⟨fun i ↦ mul_pos F.pos (T.pos i),hx⟩
  have hs : c⁻¹ * D.ht p ∈ Ico 0 (spanLen (itinerary l (D.label p)) B.r) := by
    rw [word_height,← hr]
    exact ⟨mul_nonneg (inv_pos.mpr F.pos).le (D.ht_in p).1,
      mul_lt_mul_of_pos_left (D.ht_in p).2 (inv_pos.mpr F.pos)⟩
  obtain ⟨k,hk,hy⟩ := slice _ _ hs
  obtain ⟨ha,hu⟩ := floor_read C D F.pos hl hw p rfl hk hy
  obtain ⟨hb,hv⟩ := floor_read C D F.pos hl hw q hlb.symm hk (by rw [← ht]; exact hy)
  refine ⟨ha.trans hb.symm,?_,?_⟩
  · change (C.read _).2 = (C.read _).2
    rw [hu,hv,ht]
  have hp : (D.read p).1 ∈ piece (reversal n).top T.w (D.label p) := in_piece D p
  have hq : (D.read q).1 ∈ piece (reversal n).top T.w (D.label p) := by
    rw [hlb]
    exact in_piece D q
  rw [hu,hv,mul_sub]
  exact iter_diff hl hw ((piece_smul F.pos).mpr hp) ((piece_smul F.pos).mpr hq) hk.le

theorem back_layer {E : Set C.Points} (he : C.Layer E) : D.Layer (unwrap C D c ⁻¹' E) := by
  intro p q hl ht
  have hh := F.synchronized C D hl ht
  exact he _ _ hh.1 hh.2.1

end Return
end PMix.Zip
