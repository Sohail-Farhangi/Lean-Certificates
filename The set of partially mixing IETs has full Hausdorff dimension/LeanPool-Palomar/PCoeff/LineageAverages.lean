module

public import PCoeff.LineageChords
public import PCoeff.LineageRejection
public import PMix.MaskAverage
public import PMix.MaskSmall
public import PMix.LevelPlan
public import PMix.LevelCost

/-! # Weighted observation costs and forward plans -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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


def cost (U : Atlas n) (ω : ℕ → Fin U.m) (M : ProbabilityMeasure ℝ) (j k : ℕ)
    (f : Graph → ℝ) (v : Plan) :=
  ∫ p, ∫ z, ‖v.eval (weighted U ω j f (z,p))‖ ∂(marked U ω M j : Measure (Book (n+2)))
    ∂(seen U ω j k : Measure Graph)

def planExpense (u : U.states ω) (J : ProbabilityMeasure Graph)
    (ρ : ProbabilityMeasure (Book (n+2))) (f : Graph → ℝ) (v : Plan) :=
  ∫ p, ∫ z, ‖v.eval (A.score u f (z,p))‖ ∂(ρ : Measure (Book (n+2))) ∂(J : Measure Graph)

variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

theorem cost_limit (h : Masks J b F f) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J))
    (hr : Tendsto (marked U ω M ∘ b) atTop (𝓝 ρ))
    {v : Plan} (hv : v.Forward) :
    Tendsto (fun j ↦ cost U ω M (b j) (k j) (F (b j)) v) atTop
      (𝓝 (A.planExpense u J ρ f v)) := by
  refine Weak.double (f := fun j p ↦ ‖v.eval (weighted U ω (b j) (F (b j)) p)‖)
    (g := fun p ↦ ‖v.eval (A.score u f p)‖) hj hr ?_ ?_ ?_ ?_ ?_
  · exact fun j ↦ (v.meas (A.weighted_meas (h.now _) _)).norm
  · exact (v.meas (A.score_meas h.thenMask u)).norm
  · intro j p
    filter_upwards [tuned_map (U.roofAt ω (b j)) M] with z hz
    rw [abs_of_nonneg (norm_nonneg _)]
    exact v.bounded (weighted_bound (h.now _) _ hz p)
  · intro p
    exact .of_forall fun z ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact v.bounded (A.score_bound h.thenMask u _)
  have he := ae_all_iff.mpr fun q : {q : ℚ // 0 ≤ q} ↦
    A.score_approach h hbig hb hj q q.property
  filter_upwards [he] with p hp
  filter_upwards [A.sings_limit u hr] with z hz
  apply Weak.by_seq
  intro a ha w hw
  exact (Plan.varying (f := fun j ↦ weighted U ω (b (a j)) (F (b (a j))) (w j))
    (g := A.score u f (z,p)) hv
    (fun q hq ↦ (hp ⟨q,hq⟩ z hz).comp (ha.prodMk hw))).norm

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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


def ripple (U : Atlas n) (ω : ℕ → Fin U.m) (M : ProbabilityMeasure ℝ) (j k : ℕ)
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
end PMix.Lineage.Atlas
end
