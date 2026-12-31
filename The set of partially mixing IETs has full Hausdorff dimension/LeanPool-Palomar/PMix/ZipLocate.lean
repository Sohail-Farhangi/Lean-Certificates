module

public import PMix.TilePlane
public import PMix.ZipTravel

/-! # A formula for point coordinates on a return floor -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

namespace Return
variable (C : B.Rows) (D : T.Rows)


variable {l : List (Arrow (Fin (n+1)))}
theorem locate (hc : 0 < c) (hl : Walk (reversal n) l (reversal n))
    (hw : Widths l B.w (c • T.w)) (hr : c⁻¹ • T.r = B.r ᵥ* product ℝ l)
    (p : D.Points) :
    ∃ i k, k < (itinerary l i).length ∧
      c * (D.read p).1 ∈ piece (reversal n).top (c • T.w) i ∧
      C.read (unwrap C D c p) =
        (((reversal n).iet B.w)^[k] (c * (D.read p).1),
          c⁻¹*(D.read p).2 - spanLen ((itinerary l i).take k) B.r) := by
  let i := p.val.1.val.1
  have hi := (piece_smul hc).mpr (in_piece D p)
  have hp : (D.read p).2 ∈ Ico 0 (T.r i) := p.property
  have hs : c⁻¹*(D.read p).2 ∈ Ico 0 (spanLen (itinerary l i) B.r) := by
    rw [word_height,← hr]
    exact ⟨mul_nonneg (inv_pos.mpr hc).le hp.1,mul_lt_mul_of_pos_left hp.2 (inv_pos.mpr hc)⟩
  obtain ⟨k,hk,hy⟩ := slice _ _ hs
  refine ⟨i,k,hk,hi,?_⟩
  have hx := (hl.excursion (reversal_valid n) hw hi).labels k hk
  rw [unwrap_read,← read_piece C hx hy,← travel C hl hw hi k hk.le,add_sub_cancel]

end Return
end PMix.Zip
