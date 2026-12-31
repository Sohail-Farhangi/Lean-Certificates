module

public import PMix.ObservationDiagonal
public import PMix.ZipPairs

/-! # Scaling a countable array of tests -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

open MeasureTheory PMix.Observation
namespace Return
variable (C : B.Rows) (D : T.Rows)


variable (F : Return B T c)
include F

theorem pair_time (t : ℝ) (p : D.Pair) :
    pairMap C D c (D.H.together.move t p) =
      C.H.together.move (c*t) (pairMap C D c p) :=
  Prod.ext (F.horizontal C D t p.1) (F.horizontal C D t p.2)

theorem observe {ν : Measure C.Pair} {σ : Measure D.Pair}
    (h : MeasurePreserving (pairMap C D c) σ ν)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {u : D.Pair → Y} (hu : Measurable u) :
    discrepancy ν C.H.together (u ∘ (F.pairs C D).symm) c =
      discrepancy σ D.H.together u 1 := by
  funext q I
  let S := u ⁻¹' test Y I
  let E := (F.pairs C D).symm
  have hS : MeasurableSet S := (test_meas I).preimage hu
  have hm := hS.preimage E.measurable
  have ht : Measurable (C.H.together.move (c*q)) :=
    (C.horizontal_meas _).prodMap (C.horizontal_meas _)
  have he (p : D.Pair) : E (pairMap C D c p) = p := (F.pairs C D).symm_apply_apply p
  have ha : pairMap C D c ⁻¹' (E ⁻¹' S) = S := by
    ext p
    rw [mem_preimage,mem_preimage,he]
  have hb : pairMap C D c ⁻¹' (C.H.together.move (c*q) ⁻¹' (E ⁻¹' S)) =
      D.H.together.move q ⁻¹' S := by
    ext p
    rw [mem_preimage,mem_preimage,mem_preimage,← F.pair_time C D,he]
    rfl
  rw [discrepancy,discrepancy,one_mul,preimage_comp,
    ← h.measureReal_preimage (hm.preimage ht).nullMeasurableSet,
    ← h.measureReal_preimage hm.nullMeasurableSet,hb,ha]

end Return
end PMix.Zip
