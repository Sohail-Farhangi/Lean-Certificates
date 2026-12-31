module

public import PMix.PhaseSteer
public import PMix.PhasePrefix
public import PMix.ZipPairs

/-! # The exact transfer identity for the vertical count character -/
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


variable (F : Return B T c)
include F

theorem phase_transfer (h : Steers B.r T.r c z w) (hz : Tuned z) (p : D.Points) (s : ℝ) :
    C.voice z (c⁻¹*s) (unwrap C D c p) * prephase C D c z p =
      prephase C D c z (D.V.move s p) * D.voice w s p := by
  refine h.cancel hz (a:=C.tallyAt _ _) (p:=prefixCount C D c p)
    (q:=prefixCount C D c (D.V.move s p)) (b:=D.tallyAt s p) ?_
  rw [C.tally_spec,F.prefixTime C D,F.prefixTime C D,D.tally_spec,F.vertical C D]
  ring

theorem prephase_flat {p q : D.Points} (hl : D.label p = D.label q) (ht : D.ht p = D.ht q) :
    prephase C D c z p = prephase C D c z q := by
  have he := (F.synchronized C D hl ht).2.1
  simp only [prephase,prefixCount,ht,he]

end Return
end PMix.Zip
