module
public import Witness.Sheets
/-! A two-stage measurable distal tower in coordinates. The first
stage has discrete spectrum. The second is a translation on
a compact metrizable group with its normalized invariant law.
A proper closed span of eigenvectors excludes rank one. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Torus
variable {X : Type*} [MeasurableSpace X]

variable {S : Set ℕ}

theorem rank_coin (C : Clock X) {c : X → ZMod 2} (hc : Measurable c)
    (he : Ergodic ((skew coin C.R hc).act step) (skew coin C.R hc).measure)
    (hf : FlipLimit (skew coin C.R hc) swap S) (hr : ColorReturns S) :
    RankTwo (skew coin C.R hc) C.R coin := by
  exact ⟨he,C.unique.ergodic,C.discrete,inferInstance,inferInstance,inferInstance,
    inferInstance,coin_prob,coin_inv,rfl,⟨c,hc,skew_step _ _ _⟩,
    hf.not_purePoint hr ((measurableSet_singleton (0 : ZMod 2)).preimage measurable_snd)
      (fun p => (show ∀ a : ZMod 2, 1+a=0 ↔ a ≠ 0 by decide) p.2)⟩

theorem rank_torus {a b : C1} {g : C(C1,ℝ)} (hu : UniqueLaw (rotor a b g))
    (hf : FlipLimit (rotor a b g) H S) (hr : ColorReturns S) :
    RankTwo (rotor a b g) (rotation m a) m := by
  have hp : MeasurePreserving Prod.fst (rotor a b g).measure (rotation m a).measure :=
    measurePreserving_fst (ν := m)
  have h₀ := hp.ergodic_of_ergodic_semiconj hu.ergodic
    ((rotation m a).preserves step).measurable
    (fun p => by rw [rotor,skew_step])
  obtain ⟨A,hA,hs⟩ := sheet (θ := fun _ => 0) measurable_const
  exact ⟨hu.ergodic,h₀,first_discrete a,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,rfl,
    ⟨fun x => b + wrap (g x), (show Continuous fun x => b + wrap (g x) by fun_prop).measurable,
      skew_step m (rotation m a) (c := fun x => b + wrap (g x))
      ((show Continuous fun x => b + wrap (g x) by fun_prop).measurable)⟩,
    hf.not_purePoint hr hA hs⟩

end Witness
