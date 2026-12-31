module

public import PCoeff.FabricTwists
public import PCoeff.FabricVisits
public import PCoeff.FabricPairs
public import PCoeff.FabricSync
public import PMix.PhasePrefix
public import PMix.PhaseTransfer
public import PMix.PhaseRewind
public import PMix.PhaseLaws

/-! # Transfer of a phase across the suspension coordinate change -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet (n+1))


open PMix.Twist Period Filter
open scoped Classical Topology
variable {z w : Book (n+1)}


def prefixCount (c : ℝ) (p : D.Points) :=
  Twist.first C.r (c⁻¹ * D.ht p - C.ht (unwrap C D c p))

def prephase (c : ℝ) (z : Book (n+1)) (p : D.Points) := z (prefixCount C D c p)

theorem span_coord (l : List (Fin (n+1))) (r : Fin (n+1) → ℝ) :
    ∃ a, coord r a = spanLen l r := by
  induction l with
  | nil => exact ⟨0,by simp [spanLen]⟩
  | cons i l ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨Pi.single i 1+a,?_⟩
    rw [map_add,Period.single,ha]
    simp [spanLen]

variable (F : Turn C D c)
include F

theorem prefixTime (p : D.Points) :
    coord C.r (prefixCount C D c p) = c⁻¹ * D.ht p - C.ht (unwrap C D c p) := by
  obtain ⟨l,hl,hw,hr⟩ := F.height_path
  have hs : c⁻¹ * D.ht p ∈ Ico 0 (spanLen (itinerary l (D.label p)) C.r) := by
    rw [word_height,← hr]
    exact ⟨mul_nonneg (inv_pos.mpr F.pos).le (D.ht_in p).1,
      mul_lt_mul_of_pos_left (D.ht_in p).2 (inv_pos.mpr F.pos)⟩
  obtain ⟨k,hk,hy⟩ := PMix.Zip.Return.slice _ _ hs
  obtain ⟨_,hu⟩ := floor_read C D F.pos hl hw p rfl hk hy
  apply first_spec
  obtain ⟨a,ha⟩ := span_coord ((itinerary l (D.label p)).take k) C.r
  refine ⟨a,?_⟩
  change coord C.r a = _ - (C.read (unwrap C D c p)).2
  rw [hu,ha]
  simp

omit F in
theorem prephase_valid (hz : Tuned z) : IsPhase (prephase C D c z) := by
  have hm : Measurable (prefixCount C D c) :=
    (mfirst C.r).comp ((measurable_const.mul D.mht).sub (C.mht.comp Route.measurable))
  exact ⟨(measurable_of_countable _).comp hm, fun _ ↦ hz.unit _⟩

end Route
end PMix.Fixed.Fabric
end

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet (n+1))


open PMix.Twist Period Filter
open scoped Classical Topology
variable {z w : Book (n+1)}


variable (F : Turn C D c)
include F

theorem phase_transfer (h : Steers C.r D.r c z w) (hz : Tuned z) (p : D.Points) (s : ℝ) :
    C.voice z (c⁻¹*s) (unwrap C D c p) * prephase C D c z p =
      prephase C D c z (D.V.move s p) * D.voice w s p := by
  refine h.cancel hz (a:=C.tallyAt _ _) (p:=prefixCount C D c p)
    (q:=prefixCount C D c (D.V.move s p)) (b:=D.tallyAt s p) ?_
  rw [C.tally_spec,F.prefixTime C D,F.prefixTime C D,D.tally_spec,unwrap,F.vertical]
  ring

theorem prephase_flat {p q : D.Points} (hl : D.label p = D.label q) (ht : D.ht p = D.ht q) :
    prephase C D c z p = prephase C D c z q := by
  have he := (F.synchronized C D hl ht).2.1
  simp only [prephase,prefixCount,ht,he]

end Route
end PMix.Fixed.Fabric
end

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet (n+1))


open PMix.Twist Period Filter
open scoped Classical Topology
variable {z w : Book (n+1)}


variable (F : Turn C D c)
include F

def rewind (w : Book (n+1)) (t : ℝ) := D.voice w (c*t) ∘ (F.invert C D).symm

def initialPhase (z : Book (n+1)) :=
  prephase C D c z ∘ (F.invert C D).symm

theorem rewind_phase (hw : Tuned w) (t : ℝ) : IsPhase (F.rewind C D w t) :=
  (D.voice_unit hw (c*t)).comp (F.invert C D).symm.measurable

theorem initial_phase (hz : Tuned z) : IsPhase (F.initialPhase C D z) :=
  (prephase_valid C D hz).comp (F.invert C D).symm.measurable

theorem transfer_old (h : Steers C.r D.r c z w) (hz : Tuned z) (t : ℝ) (p : C.Points) :
    C.voice z t p * F.initialPhase C D z p =
      F.initialPhase C D z (C.V.move t p) * F.rewind C D w t p := by
  let E := F.invert C D
  have hu : unwrap C D c (E.symm p) = p := E.apply_symm_apply p
  have ht : E.symm (C.V.move t p) = D.V.move (c*t) (E.symm p) := by
    apply E.injective
    rw [E.apply_symm_apply]
    change _ = unwrap C D c _
    unfold unwrap at hu
    rw [unwrap,F.vertical,hu,inv_mul_cancel_left₀ F.pos.ne']
  have ha := F.phase_transfer C D h hz (E.symm p) (c*t)
  rw [hu,inv_mul_cancel_left₀ F.pos.ne',← ht] at ha
  exact ha

end Route
end PMix.Fixed.Fabric
end

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet (n+1))


open PMix.Twist Period Filter
open scoped Classical Topology
variable {z w : Book (n+1)}


variable (F : Turn C D c)
include F

theorem seam_mass (hw : Tuned w) (t : ℝ) :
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

end Route
end PMix.Fixed.Fabric
end
