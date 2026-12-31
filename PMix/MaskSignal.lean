module

public import PMix.MaskNow
public import PMix.PlanLimit

/-! # The corresponding observable in intrinsic suspension coordinates -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}


def signal (u : U.states ω) (f : Graph → ℝ) (p : (A.Frame u).Air) : ℂ :=
  f ((A.Frame u).snapshot p.2)

theorem signal_meas (h : Mask f) (u : U.states ω) : Measurable (A.signal u f) :=
  Complex.continuous_ofReal.measurable.comp
    (h.meas.comp ((A.Frame u).snapshot_emb.measurable.comp measurable_snd))

theorem signal_bound (h : Mask f) (u : U.states ω) (p : (A.Frame u).Air) :
    ‖A.signal u f p‖ ≤ 1 := by
  rw [signal,Complex.norm_real,Real.norm_eq_abs]
  exact h.bound _

theorem intrinsic_prob (u : U.states ω) (J : ProbabilityMeasure Graph) :
    IsProbabilityMeasure (A.intrinsic u J) := by
  constructor
  rw [intrinsic,Measure.map_apply (A.Frame u).mdecode MeasurableSet.univ,preimage_univ,measure_univ]

theorem signal_good (h : Mask f) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J))
    (ρ : Measure (Book (n+2))) [IsProbabilityMeasure ρ] :
    Admissible (ρ.prod (A.intrinsic u J)) (A.Frame u).ride (A.Frame u).engine (A.signal u f) := by
  have : IsProbabilityMeasure (A.intrinsic u J) := A.intrinsic_prob u J
  exact ⟨fun q ↦ (MeasurePreserving.id _).prod (A.intrinsic_preserves hbig hb hj q),
    (A.Frame u).engine_one,A.signal_meas h u,A.signal_bound h u⟩

def score (u : U.states ω) (f : Graph → ℝ) (p : Book (n+2) × Graph) (q : ℚ) :=
  act (A.Frame u).ride (A.Frame u).engine q (A.signal u f) (p.1,(A.Frame u).decode p.2)

theorem score_eval {z : Book (n+2)} (hz : Tuned z) (u : U.states ω) (p : Graph) (q : ℚ) :
    A.score u f (z,p) q = z (A.crossThen u q p.1) * conj (z (A.crossThen u q p.2)) *
      f (A.motion u q p) := by
  rw [score,act,Board.Rows.engine,ite_eq_left hz]
  rfl

theorem score_meas (h : Mask f) (u : U.states ω) (q : ℚ) :
    Measurable (fun p ↦ A.score u f p q) :=
  (((A.Frame u).engine_one q).1.mul ((A.signal_meas h u).comp
    ((A.Frame u).ride_meas q))).comp (measurable_id.prodMap (A.Frame u).mdecode)

theorem score_bound (h : Mask f) (u : U.states ω) (p : Book (n+2) × Graph) (q : ℚ) :
    ‖A.score u f p q‖ ≤ 1 := by
  rw [score,act,norm_mul,((A.Frame u).engine_one q).2,one_mul]
  exact A.signal_bound h u _

end Admitted
end PMix.Reversal.Atlas
