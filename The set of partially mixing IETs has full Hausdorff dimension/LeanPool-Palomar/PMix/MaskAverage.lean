module

public import PMix.MaskApproach
public import PMix.PhaseMarked

/-! # Convergence of the norm of each finite twisted average -/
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


def cost (U : Atlas n) (ω : ℕ → Fin U.L.m) (M : ProbabilityMeasure ℝ) (j k : ℕ)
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
  filter_upwards [tuned_limit hr] with z hz
  apply Weak.by_seq
  intro a ha w hw
  exact (Plan.varying (f := fun j ↦ weighted U ω (b (a j)) (F (b (a j))) (w j))
    (g := A.score u f (z,p)) hv
    (fun q hq ↦ (hp ⟨q,hq⟩ z hz).comp (ha.prodMk hw))).norm

end Admitted
end PMix.Reversal.Atlas
