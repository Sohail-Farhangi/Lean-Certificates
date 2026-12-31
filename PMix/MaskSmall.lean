module

public import PMix.MaskAverage

/-! # Identifying the limiting cost and making it arbitrarily small -/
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


variable {ρ : ProbabilityMeasure (Book (n+2))}

theorem expense_eq (h : Mask f) (u : U.states ω) (J : ProbabilityMeasure Graph)
    (ρ : ProbabilityMeasure (Book (n+2))) (v : Plan) :
    A.planExpense u J ρ f v = ∫ p, ‖(A.Frame u).planMean (A.signal u f) v p‖
      ∂(ρ : Measure (Book (n+2))).prod (A.intrinsic u J) := by
  let C := A.Frame u
  have : IsProbabilityMeasure (A.intrinsic u J) := A.intrinsic_prob _ _
  have hm : Measurable (C.planMean (A.signal u f) v) :=
    v.meas (fun q ↦ (C.engine_one q).1.mul ((A.signal_meas h u).comp (C.ride_meas q)))
  have hi : Integrable (C.planMean (A.signal u f) v)
      ((ρ : Measure (Book (n+2))).prod (A.intrinsic u J)) := by
    apply test_int hm
    intro p
    apply v.bounded
    intro q
    rw [act,norm_mul,(C.engine_one q).2,one_mul]
    exact A.signal_bound h _ _
  rw [integral_prod_symm _ hi.norm,intrinsic,
    integral_map C.mdecode.aemeasurable
      (hm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable]
  rfl

theorem expense_small (h : Masks J b F f) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J))
    (hr : (A.Frame u).Alone (A.intrinsic u J) (ρ : Measure (Book (n+2))))
    {ε : ℝ} (he : 0 < ε) :
    ∃ v : Plan, v.Forward ∧ A.planExpense u J ρ f v < ε := by
  have : IsProbabilityMeasure (A.intrinsic u J) := A.intrinsic_prob _ _
  obtain ⟨v,hv,hc⟩ := (A.Frame u).small_forward hr
    (A.signal_good h.thenMask hbig hb hj _) (by
      intro p hp
      change (↑(f ((A.Frame u).snapshot p.2)) : ℂ) = 0
      rw [h.off _ (congrArg (A.Frame u).read hp),Complex.ofReal_zero]) he
  exact ⟨v,hv,by rw [A.expense_eq h.thenMask]; exact hc⟩

end Admitted
end PMix.Reversal.Atlas
