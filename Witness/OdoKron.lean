module
public import Witness.KronErgodic
/-! In the two-point case, flip-invariant vectors come from the base. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter MeasureTheory Set
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem coin_ae {P : ZMod 2 → Prop} (h : ∀ᵐ a ∂coin, P a) : ∀ a, P a := by
  intro a
  apply ae_iff_of_countable.mp h
  simp [coin,Measure.smul_apply]

theorem depends {f : X × ZMod 2 → ℂ} [IsProbabilityMeasure μ]
    (h : f ∘ swap =ᵐ[μ.prod coin] f) :
    f =ᵐ[μ.prod coin] (fun x => f (x,0)) ∘ Prod.fst := by
  have hb := Measure.ae_ae_of_ae_prod h
  have hm : MeasurePreserving Prod.fst (μ.prod coin) μ := measurePreserving_fst
  filter_upwards [hm.quasiMeasurePreserving.ae hb] with p hp
  obtain ⟨x,a⟩ := p
  have hu : f (x,1) = f (x,0) := by
    simpa [swap] using coin_ae hp 0
  change f (x,a) = f (x,0)
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl|rfl
  · rfl
  · exact hu

variable {C : Clock X} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem Placed.kronecker (h : Placed C T ε η) (hr : Recurring (along T C.P)) :
    Kronecker (C.Q T) C.R Prod.fst := by
  refine ⟨measurePreserving_fst (ν := coin),.of_forall ?_,C.discrete,?_⟩
  · intro p
    rw [Clock.Q,skew_step]
  · intro f hf
    have hJ := h.strong.fixed hr.colors hf
    let a : Lp ℂ 2 (C.R.measure.prod coin) := f
    have hJ' : pull (swap_measure C.R.measure) swap_twice a = a := hJ
    have he := pull_ae (swap_measure C.R.measure) swap_twice a
    rw [hJ'] at he
    exact ⟨fun x => a (x,0),
      (Lp.stronglyMeasurable a).measurable.comp (measurable_id.prodMk measurable_const),
      depends he.symm⟩

theorem Placed.ergodic (h : Placed C T ε η) (hr : Recurring (along T C.P)) :
    Ergodic ((C.Q T).act step) (C.Q T).measure :=
  (h.kronecker hr).ergodic C.unique.ergodic

end Witness
