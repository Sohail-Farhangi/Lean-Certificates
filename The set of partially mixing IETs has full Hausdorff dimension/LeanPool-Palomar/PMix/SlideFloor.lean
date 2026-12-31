module

public import PMix.SlideWeights
public import PMix.ZipCompose

/-! # One old floor for an entire new horizontal segment -/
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

theorem floor_read (hc : 0 < c) (hl : Walk (reversal n) l (reversal n))
    (hw : Widths l B.w (c • T.w)) (p : D.Points) (hi : D.label p = i)
    (hk : k < (itinerary l i).length)
    (hy : c⁻¹*D.ht p - spanLen ((itinerary l i).take k) B.r ∈ Ico 0
      (B.r (itinerary l i)[k])) :
    C.label (unwrap C D c p) = (itinerary l i)[k] ∧
    C.read (unwrap C D c p) =
      (((reversal n).iet B.w)^[k] (c * (D.read p).1),
        c⁻¹*D.ht p - spanLen ((itinerary l i).take k) B.r) := by
  have hp := (piece_smul hc).mpr (in_piece D p)
  change p.val.1.val.1 = i at hi
  rw [hi] at hp
  have hv := reversal_valid n
  have hx := (hl.excursion hv hw hp).labels k hk
  have he : C.read (unwrap C D c p) =
      (((reversal n).iet B.w)^[k] (c * (D.read p).1),
        c⁻¹*D.ht p - spanLen ((itinerary l i).take k) B.r) := by
    rw [unwrap_read,← read_piece C hx hy,← travel C hl hw hp k hk.le,add_sub_cancel]
    rfl
  refine ⟨?_,he⟩
  have hu := in_piece C (unwrap C D c p)
  rw [he] at hu
  exact piece_unique B.pos hu hx (hv.2.2 _).1 (hv.2.2 _).1

theorem iter_diff (hl : Walk (reversal n) l (reversal n))
    {w : Fin (n+1) → ℝ} (hw : Widths l B.w w)
    {u v : ℝ} (hu : u ∈ piece (reversal n).top w i)
    (hv : v ∈ piece (reversal n).top w i)
    (hk : k ≤ (itinerary l i).length) :
    ((reversal n).iet B.w)^[k] u - ((reversal n).iet B.w)^[k] v = u-v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := reversal_valid n
    have hs : k < (itinerary l i).length := hk
    have hx := (hl.excursion hp hw hu).labels k hs
    have hy := (hl.excursion hp hw hv).labels k hs
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hp.iet_apply B.pos hx,
      hp.iet_apply B.pos hy,add_sub_add_right_eq_sub,ih hs.le]

end Return
end PMix.Zip
