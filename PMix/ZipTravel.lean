module

public import PMix.ZipUnwrap
public import PMix.ZipColumn

/-! # Location in an old tower from the return word -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

namespace Return
variable (C : B.Rows) (D : T.Rows)


variable {l : List (Arrow (Fin (n+1)))} {w : Fin (n+1) → ℝ}
    {i : Fin (n+1)} {u : ℝ}

theorem travel (hl : Walk (reversal n) l (reversal n)) (hw : Widths l B.w w)
    (hu : u ∈ piece (reversal n).top w i) (k : ℕ) (hk : k ≤ (itinerary l i).length)
    (y : ℝ) : C.put u (spanLen ((itinerary l i).take k) B.r + y) =
      C.put (((reversal n).iet B.w)^[k] u) y := by
  induction k generalizing y with
  | zero => simp [spanLen]
  | succ k ih =>
    have h₀ : k < (itinerary l i).length := hk
    have h := (hl.excursion (reversal_valid n) hw hu).labels k h₀
    rw [List.take_succ_eq_append_getElem h₀,spanLen_append,add_assoc]
    have hs (j : Fin (n+1)) : spanLen [j] B.r = B.r j := by simp [spanLen]
    rw [hs,ih (by omega),Function.iterate_succ_apply',at_piece C h]

theorem unwrap_read (p : D.Points) (c : ℝ) : unwrap C D c p =
    C.put (c * (D.read p).1) (c⁻¹ * (D.read p).2) := rfl

end Return
end PMix.Zip
