module
public import Witness.BaseErgodic
public import Mathlib.Dynamics.Ergodic.Function
/-! Joint invariance under the action and fiber flip gives constancy. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter
variable {X : Type*} [MeasurableSpace X]

def WeaklyMixing (T : Dyn X) : Prop :=
  ∀ f, Eigen T.koopmanRep f → ∃ c : ℂ, ∀ᵐ x ∂T.measure, f x = c

def MildlyMixing (T : Dyn X) : Prop :=
  ∀ f, Returns T.koopmanRep f → ∃ c : ℂ, ∀ᵐ x ∂T.measure, f x = c

namespace Tower.Plan
variable {C : Clock X} {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem constant (hr : SpaceRoom C T ε η) {f : Lp ℂ 2 C.law}
    (h1 : B.towerU T step f = f) (h2 : B.V T f = f) :
    ∃ c : ℂ, ∀ᵐ x ∂C.law, f x = c := by
  let b := fun x : X => f (x,0)
  have hm : Measurable b :=
    (Lp.stronglyMeasurable f).measurable.comp (measurable_id.prodMk measurable_const)
  have hf : ⇑f =ᵐ[C.law] b ∘ Prod.fst := by
    have e := pull_ae (swap_measure C.R.measure) swap_twice f
    change pull (swap_measure C.R.measure) swap_twice f = f at h2
    rw [h2] at e
    exact depends e.symm
  have e : ⇑f ∘ (B.system T).act step =ᵐ[C.law] ⇑f := by
    have h := koop_ae (B.system T) step f
    change (B.system T).koopmanRep step f = f at h1
    rw [h1] at h
    exact h.symm
  have hb : b ∘ B.base.act step =ᵐ[C.R.measure] b := by
    have hu : (b ∘ Prod.fst) ∘ (B.system T).act step =ᵐ[C.law] b ∘ Prod.fst :=
      (((B.system T).preserves step).quasiMeasurePreserving.ae_eq_comp hf).symm.trans
        (e.trans hf)
    filter_upwards [Measure.ae_ae_of_ae_prod hu] with x hx
    exact coin_ae hx 0
  obtain ⟨c,hc⟩ := (B.base_ergodic hr).ae_eq_const_of_ae_eq_comp_ae hm.aestronglyMeasurable hb
  have hp : MeasurePreserving Prod.fst C.law C.R.measure := measurePreserving_fst (ν := coin)
  exact ⟨c,hf.trans (hp.quasiMeasurePreserving.ae_eq_comp hc)⟩
end Tower.Plan
end Witness
