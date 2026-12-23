module
public import Witness.Halves
public import Witness.Theta
/-! Identification of the two-point quotient with the torus rotation. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {θ : C1 → C1}

theorem quotient_measure (h : Measurable θ) :
    MeasurePreserving (quotient θ) area area := by
  have v (x : C1) : MeasurePreserving (fun y : C1 => (2:ℕ) • y - θ x) m m := by
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_right m (-θ x)).comp (circle_scaling (by decide : 0 < 2))
  exact (MeasurePreserving.id m).skew_product
    (g := fun x y => (2:ℕ) • y - θ x) (by unfold Function.uncurry; fun_prop)
    (.of_forall fun x => (v x).map_eq)

theorem H_free (p : Square) : H p ≠ p := by
  intro h
  have hh : half = 0 := add_left_cancel
    (show p.2+half = p.2+0 from (congrArg Prod.snd h).trans (add_zero _).symm)
  have hp := half_norm
  rw [hh,norm_zero] at hp
  norm_num at hp

theorem sheet (h : Measurable θ) :
    ∃ A : Set Square, MeasurableSet A ∧ ∀ p, H p ∈ A ↔ p ∉ A := by
  refine ⟨{p | p = choosePoint θ (quotient θ p)},
    measurableSet_eq_fun measurable_id ((choosePoint_meas h).comp (quotient_meas h)),?_⟩
  intro p
  simp only [mem_ofPred_eq,quotient_half]
  constructor
  · exact fun he he' => H_free p (he.trans he'.symm)
  · intro he
    exact (congrArg H ((preimages θ p).resolve_left he)).trans (H_twice _)

theorem H_factors (θ : C1 → C1) {f : Square → ℂ}
    (hf : f ∘ H =ᵐ[area] f) : f =ᵐ[area] (f ∘ choosePoint θ) ∘ quotient θ := by
  filter_upwards [hf] with p hp
  dsimp only [Function.comp_apply] at *
  rcases preimages θ p with h|h
  · exact congrArg f h
  · exact hp.symm.trans (congrArg f ((congrArg H h).trans (H_twice _)))

def bottom (a b : C1) := rotation area (a,(2:ℕ) • b)

theorem intertwine {a b : C1} {g : C(C1,ℝ)}
    (he : ∀ᵐ x ∂m, θ (x+a) - θ x = (2:ℕ) • wrap (g x)) {μ : Measure Square}
    (hp : MeasurePreserving Prod.fst μ m) :
    ∀ᵐ p ∂μ, quotient θ ((rotor a b g).act step p) = (bottom a b).act step (quotient θ p) := by
  filter_upwards [hp.quasiMeasurePreserving.ae he] with p hh
  rw [bottom,rotate,rotor_step]
  apply Prod.ext
  · exact add_comm _ _
  · simp only [quotient,Prod.snd_add,smul_add]
    rw [← hh]
    abel
end Witness.Torus
