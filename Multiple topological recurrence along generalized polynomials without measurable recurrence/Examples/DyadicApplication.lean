import Witness

/-! A use of the single-file certificate. With periods 2^i we obtain
four events of measure greater than 49/100 for one and the same set.
The last clause tests the weak limit for the very same fourth action. -/

open Witness Witness.Submission Witness.Torus MeasureTheory Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace Inspect

def dyadic : Periods where
  P i := 2^i
  positive i := pow_pos (by decide) i
  grows := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  divides h := pow_dvd_pow _ h

def LargeEvent {X : Type} [MeasurableSpace X] (T : Dyn X) (S : Set ℕ) : Prop :=
  ∃ E : Set X, MeasurableSet E ∧ 49/100 < T.measure.real E ∧
    ∀ n ∈ S, E ∩ (T.act step)^[n] ⁻¹' E = ∅

theorem iterate {X : Type} [MeasurableSpace X] (T : Dyn X) (n : ℕ) :
    (T.act step)^[n] = advance T n := by
  induction n with
  | zero => exact (advance_zero _).symm
  | succ n ih =>
    rw [Function.iterate_succ',ih]
    exact funext fun x => (advance_succ _ n x).symm

theorem big {X : Type} [MeasurableSpace X] {T : Dyn X} {S : Set ℕ} {E : Set X}
    (he : Avoids T S (1/100) E) : LargeEvent T S := by
  refine ⟨E,he.measurable,?_,fun n hn => ?_⟩
  · linarith [he.large]
  · rw [iterate]
    exact he.empty n hn

abbrev Pair := dyadic.Limit × ZMod 2

theorem dyadic_test :
    ∃ S : Set ℕ, S.Infinite ∧ 0 ∉ S ∧ ColorReturns S ∧
    (∃ (c : dyadic.Limit → ZMod 2) (hc : Measurable c),
      LargeEvent (skew coin dyadic.clock.R hc) S) ∧
    (∃ (a b : C1) (g : C(C1,ℝ)), LargeEvent (rotor a b g) S) ∧
    (∃ T : Dyn Pair, WeaklyMixing T ∧ LargeEvent T S) ∧
    (∃ U : Dyn Pair, MildlyMixing U ∧ LargeEvent U S ∧
      ∃ V : Lp ℂ 2 U.measure ≃ₗᵢ[ℂ] Lp ℂ 2 U.measure,
        ∀ f g : Lp ℂ 2 U.measure,
          Tendsto (fun n : ℕ => ⟪f,(U.koopmanRep step ^ n) g⟫_ℂ)
            (atTop ⊓ principal S)
            (𝓝 ⟪f,V ((5/8:ℂ) • g + (3/16:ℂ) •
              (U.koopmanRep step g + (U.koopmanRep step)⁻¹ g))⟫_ℂ)) := by
  obtain ⟨S,h0,hi,_,_,hc,_,ho,ht,hw,hm⟩ :=
    inverseLimit.{0,0} dyadic (1/100) (by norm_num) (by norm_num)
  obtain ⟨c,hc',_,_,_,_,_,_,hp⟩ := ho
  obtain ⟨a,b,g,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hq⟩ := ht
  obtain ⟨T,hW,_,_,hr⟩ := hw
  obtain ⟨U,hM,_,_,hL,_,hs⟩ := hm
  refine ⟨S,hi,h0,hc,⟨c,hc',big hp⟩,⟨a,b,g,big hq⟩,⟨T,?_,big hr⟩,
    ⟨U,?_,big hs,pull hL.preserves hL.twice,hL.coefficients⟩⟩
  · rintro f ⟨z,_,hf⟩
    exact hW f z hf
  · rintro f ⟨s,hu,hv⟩
    apply hM f s hu
    simpa only [atTime_pow,map_pow] using hv
end Inspect
#print axioms Inspect.dyadic_test
