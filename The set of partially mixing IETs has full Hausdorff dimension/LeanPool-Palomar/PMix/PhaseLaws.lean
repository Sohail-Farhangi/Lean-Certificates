module

public import PMix.PhaseRewind
public import PMix.PhaseSeams
public import PMix.ZipArea

/-! # Change of area and pair measures for transported characters -/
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

theorem seam_mass [Countable K] (hw : Tuned w) (t : ℝ) :
    C.area.real (seams (F.rewind C D w t)) = D.area.real (seams (D.voice w (c*t))) := by
  rw [← (F.preserve C D).measureReal_preimage
    (mseams (F.rewind_phase C D hw t)).nullMeasurableSet]
  have he (p : D.Points) : F.rewind C D w t (unwrap C D c p) = D.voice w (c*t) p :=
    congrArg (D.voice w (c*t)) ((F.invert C D).symm_apply_apply p)
  congr 1
  ext p
  simp only [mem_preimage,seams,mem_ofPred_eq,he]

theorem rewind_diff {ν : Measure C.Pair} {σ : Measure D.Pair}
    (h : MeasurePreserving (pairMap C D c) σ ν) (hw : Tuned w) (t : ℝ) :
    diff ν (F.rewind C D w t) = diff σ (D.voice w (c*t)) := by
  let g := F.rewind C D w t
  have hg : Measurable g := (F.rewind_phase C D hw t).1
  have hu : Measurable (fun p : C.Pair ↦ ‖g p.1 - g p.2‖) :=
    ((hg.comp measurable_fst).sub (hg.comp measurable_snd)).norm
  have he (p : D.Points) : g (unwrap C D c p) = D.voice w (c*t) p :=
    congrArg (D.voice w (c*t)) ((F.invert C D).symm_apply_apply p)
  unfold Twist.diff
  have ha := integral_map (μ:=σ) h.measurable.aemeasurable hu.aestronglyMeasurable
  rw [h.map_eq] at ha
  refine ha.trans ?_
  apply integral_congr_ae
  exact .of_forall fun p ↦ congrArg norm (congrArg₂ (· - ·) (he p.1) (he p.2))

theorem rewind_good {ν : Measure C.Pair} {σ : Measure D.Pair}
    (h : MeasurePreserving (pairMap C D c) σ ν) (hw : Tuned w) {d : ℝ}
    (hd : Good σ (D.voice w) d) : Good ν (F.rewind C D w) d := by
  intro t
  rw [F.rewind_diff C D h hw]
  exact hd _

end Return
end PMix.Zip
