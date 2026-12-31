module

public import PMix.TwistMixed
public import PMix.TwistReject
public import PMix.PhaseChamber

/-! # The rational twisted action on the product of a phase law and a joining -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

open PMix.Components

open ProbabilityTheory
open scoped ProbabilityTheory
variable {π : Measure (Book (n+1))}


abbrev Air := Book (n+1) × C.Pair

def ride (q : ℚ) : C.Air → C.Air :=
  Prod.map id (C.V.together.move q)

def engine (q : ℚ) (p : C.Air) :=
  if Tuned p.1 then C.beat p.1 q p.2 else 1

theorem ride_meas (q : ℚ) : Measurable (C.ride q) :=
  measurable_id.prodMap (C.both_meas _)

theorem engine_one (q : ℚ) : IsPhase (C.engine q) := by
  constructor
  · have hm : Measurable (fun p : C.Air ↦ C.voice p.1 q p.2.1) :=
      mread measurable_fst ((C.mtally _).comp measurable_snd.fst)
    have hn : Measurable (fun p : C.Air ↦ C.voice p.1 q p.2.2) :=
      mread measurable_fst ((C.mtally _).comp measurable_snd.snd)
    exact Measurable.ite (tuned_closed.measurableSet.preimage measurable_fst)
      (hm.mul (Complex.continuous_conj.measurable.comp hn)) measurable_const
  intro p
  unfold engine
  split
  · rename_i h; exact (C.beat_one h _).2 _
  exact norm_one

def Alone (ν : Measure C.Pair) (π : Measure (Book (n+1))) :=
  ∀ f : C.Air → ℂ, Measurable f → Hull.Fixed (π.prod ν) C.ride C.engine f →
    ∀ᵐ p ∂π.prod ν, p.2.1 ≠ p.2.2 → f p = 0

theorem alone_reject [IsFiniteMeasure ν] [IsFiniteMeasure π]
    (ht : ∀ᵐ z ∂π, Tuned z) (h : C.Rejects ν π) : C.Alone ν π := by
  intro f hf hi
  suffices h₀ : ∀ᵐ p ∂π.prod ν, f p = 0 from h₀.mono fun _ hp _ ↦ hp
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf measurable_const)).mpr ?_
  have ha := ae_all_iff.mpr fun q : ℚ ↦ Measure.ae_ae_of_ae_prod (hi q)
  filter_upwards [ha,h,ht] with z hz hh hu
  apply hh (fun p ↦ f (z,p)) (hf.comp measurable_prodMk_left)
  intro q
  filter_upwards [hz q] with p hp
  change C.engine q (z,p) * f (C.ride q (z,p)) = f (z,p) at hp
  rw [engine,ite_eq_left hu] at hp
  exact hp

end PMix.Sectors.Board.Rows
