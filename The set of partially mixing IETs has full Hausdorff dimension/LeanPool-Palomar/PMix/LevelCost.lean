module

public import PMix.LevelPlan

/-! # Domination by the mean cost over the marked frequency law -/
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


def ripple (U : Atlas n) (ω : ℕ → Fin U.L.m) (M : ProbabilityMeasure ℝ) (j k : ℕ)
    (f : Graph → ℝ) := ∫ t, ‖oscill U ω j k f t‖ ∂(M : Measure ℝ)

include A in
theorem ripple_bound (M : ProbabilityMeasure ℝ) (j k : ℕ) (h : Mask f) (v : Plan) :
    ripple U ω M j k f ≤ cost U ω M j k f v := by
  let g := fun p : ℝ × Graph ↦
    v.eval (weighted U ω j f (record (U.roofAt ω j) p.1,p.2))
  let m := (M : Measure ℝ)
  let ν := (seen U ω j k : Measure Graph)
  have hm : Measurable (fun p ↦ v.eval (weighted U ω j f p)) :=
    v.meas (A.weighted_meas h j)
  have mg : Measurable g := hm.comp ((record_continuous _).measurable.prodMap measurable_id)
  have hi : Integrable g (m.prod ν) :=
    test_int mg fun p ↦ v.bounded (weighted_bound h _ (record_tuned _ _) _)
  have he : Integrable (oscill U ω j k f) m := test_int (oscill_meas j k h) (oscill_bound j k h)
  calc
    _ ≤ ∫ t, ∫ p, ‖g (t,p)‖ ∂ν ∂m :=
      integral_mono he.norm hi.norm.integral_prod_left (fun t ↦ A.oscill_plan j k h t v)
    _ = ∫ p, ∫ t, ‖g (t,p)‖ ∂m ∂ν := integral_integral_swap hi.norm
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun p ↦ ?_
      exact (integral_map (record_continuous (U.roofAt ω j)).measurable.aemeasurable
        ((hm.norm.comp (measurable_id.prodMk (measurable_const (a := p)))).aestronglyMeasurable
          (μ := m.map (record (U.roofAt ω j))))).symm

theorem ripple_zero (h : Masks J b F f) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J))
    (hr : Tendsto (marked U ω M ∘ b) atTop (𝓝 ρ))
    (ha : (A.Frame u).Alone (A.intrinsic u J) (ρ : Measure (Book (n+2)))) :
    Tendsto (fun j ↦ ripple U ω M (b j) (k j) (F (b j))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ hlt ↦ .of_forall fun _ ↦ hlt.trans_le (integral_nonneg fun _ ↦ norm_nonneg _)
  intro ε he
  obtain ⟨v,hv,hc⟩ := A.expense_small h hbig hb hj ha he
  filter_upwards [(A.cost_limit h hbig hb hj hr hv).eventually (gt_mem_nhds hc)] with j hj'
  exact (A.ripple_bound M _ _ (h.now _) v).trans_lt hj'

end Admitted
end PMix.Reversal.Atlas
