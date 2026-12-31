module

public import PMix.OrbitMeet
public import PMix.SectorMotion
public import PMix.ReadTransfer

/-! # A quantitative event bound for the action of a flow -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


def boundary (E : Set X) : Set (X × X) := {p | ¬ (p.1 ∈ E ↔ p.2 ∈ E)}

def drift (T : Motion X) (t : ℝ) (E : Set X) := {x | ¬ (x ∈ E ↔ T.move t x ∈ E)}

theorem drift_hit [IsProbabilityMeasure m] (hm : ∀ t, MeasurePreserving (T.move t) m m)
    (he : ErgodicLaw (fun t ↦ ⇑(T.move t)) m) {E : Set X} (hs : MeasurableSet E)
    {b : ℝ} (h : ∀ t : ℝ, 0 ≤ t → m.real (drift T t E) ≤ b) :
    m.real E * m.real Eᶜ ≤ b := by
  have ha (u v : ℝ) : T.move u ∘ T.move v = T.move (u+v) := by
    ext x
    rw [Function.comp_apply,← T.add,add_comm]
  refine he.overlap hm hs.compl ha (funext T.zero) (fun t ↦ ?_)
  rcases le_total 0 t with ht|ht
  · refine (measureReal_mono (μ:=m) ?_).trans (h t ht)
    intro x hx
    exact fun heq ↦ hx.1 (heq.mp hx.2)
  rw [← (hm (-t)).measureReal_preimage
    ((hs.compl.preimage (hm t).measurable).inter hs).nullMeasurableSet]
  refine (measureReal_mono ?_).trans (h (-t) (neg_nonneg.mpr ht))
  intro x hx
  have hh : T.move t (T.move (-t) x) ∉ E := hx.1
  rw [← T.add,neg_add_cancel,T.zero] at hh
  exact fun heq ↦ hh (heq.mpr hx.2)

end PMix.Twist
