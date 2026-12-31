module

public import PMix.LevelOscill
public import PMix.MaskSmall

/-! # Bounding the oscillation by a finite forward average -/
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

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}


theorem plan_dilate (v : Plan) (w : ℂ) (g : ℚ → ℂ) :
    v.eval (fun q ↦ w * g q) = w * v.eval g := by
  induction v with
  | time _ => rfl
  | half p r hp hr => rw [Plan.eval,hp,hr,Plan.eval]; ring

include A in
theorem oscill_plan (j k : ℕ) (h : Mask f) (t : ℝ) (v : Plan) :
    ‖oscill U ω j k f t‖ ≤
      ∫ p, ‖v.eval (weighted U ω j f (record (U.roofAt ω j) t,p))‖
        ∂(seen U ω j k : Measure Graph) := by
  let g := fun p q ↦ phase (t*levelDiff U ω j p) * weighted U ω j f (record (U.roofAt ω j) t,p) q
  have hm (q : ℚ) : Measurable (fun p ↦ g p q) :=
    ((phase_level_cont (U := U) (ω := ω) j).measurable.comp
      (measurable_const.prodMk measurable_id)).mul
        ((A.weighted_meas h j _).comp (measurable_const.prodMk measurable_id))
  have hb (p q) : ‖g p q‖ ≤ 1 := by
    unfold g
    rw [norm_mul,norm_phase,one_mul]
    exact weighted_bound h _ (record_tuned _ _) p q
  rw [← v.fixedMean hm hb (A.oscill_shift j k h t)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [g]
  rw [plan_dilate v _ (weighted U ω j f (record (U.roofAt ω j) t,p)),norm_mul,norm_phase,one_mul]

end Admitted
end PMix.Reversal.Atlas
