module
public import Palomar.Challenge
public import Witness.EventTest
public import Witness.Infinite
public import Witness

/-! Proofs of the review targets, with no extra hypotheses.
The same quadruple of systems delivers all the asserted limits. -/
@[expose] public section
noncomputable section
namespace Witness.Submission
open Mixing Torus MeasureTheory Filter
open scoped Topology InnerProductSpace
universe u v w
variable {X : Type u} [MeasurableSpace X] {C : Clock X} {S : Set ℕ} {η : ℝ}

theorem strong {T : Dyn X} {J : X → X} (h : FlipLimit T J S) : Strong T J S := by
  refine ⟨h.preserves,h.twice,h.commutes,fun f => ?_,fun f => ?_⟩
  · simpa only [atTime_pow,map_pow] using h.strong f
  · simpa only [atTime_pow,map_pow] using h.rigid f

theorem odometer (hr : Recurring S) (h : OdometerWitness C S η) : Odometer C S η := by
  obtain ⟨c,hc,he,hk,_,hf,ha⟩ := h
  refine ⟨c,hc,rank_coin C hc he hf hr.colors,?_,hk,sheets_swap,strong hf,ha⟩
  intro x e
  rw [skew_step]
  exact Prod.ext rfl (add_comm _ _)

theorem analytic (hr : Recurring S) (h : AnalyticWitness S η) : TorusCase S η := by
  obtain ⟨a,b,g,θ,hm,hg,ht,hs,hd,hdist,ho,hu,hk,_,hf,ha⟩ := h
  exact ⟨a,b,g,θ,hm,hg,ht,hs,hd,hdist,ho,hu,rank_torus hu hf hr.colors,hk,
    sheets_torus θ,strong hf,ha⟩

theorem weak (h : RigidWitness X S η) : Weak X S η := by
  obtain ⟨T,he,hf,ha⟩ := h
  exact ⟨T,fun f _ hz => he f (eigen_of_scalar hz),strong hf,ha⟩

theorem mild (C : Clock X) (hr : Recurring S) (h : MildWitness.{v,u} X S η) :
    Mild.{u,v} X S η := by
  obtain ⟨T,hm,hf,hg,hs,ha⟩ := h
  refine ⟨T,?_,fun p hp hS => ⟨hg p hp hS,hf.equation.inverses (T := T) hp hS⟩,
    ⟨C.hasSpectralType T,?_⟩,
    ⟨hf.preserves,hf.twice,hf.commutes,equation_1_4 hf⟩,ha⟩
  · intro f a h₁ h₂
    exact hm f ⟨a,h₁,by simpa only [atTime_pow,map_pow] using h₂⟩
  · intro K _ _ _ W hw
    exact ⟨hs W hw,vector_singular (hf.equation.reduced (T := T) hr.times W hw)⟩

theorem theoremA_and_1_4 (C : Clock X) (η : ℝ) (hη : 0 < η) (hu : η < 1/2) :
    ∃ S, Conclusion.{u,v,w} C η S := by
  obtain ⟨S,hr,ha,hb,hc,hd⟩ := Witness.theoremA.{v,u} C hη hu
  exact ⟨S,hr.times.1,hr.times.infinite,hr.times.sequence,hr.free,hr.colors,
    ColorReturns.allOpenReturns hr.colors,odometer hr ha,analytic hr hb,weak hc,mild C hr hd⟩

theorem solve : TheoremA.{u,v,w} := fun {_} [_] => theoremA_and_1_4

theorem inverseLimit : InverseLimitTheoremA.{v,w} := fun D => theoremA_and_1_4 D.clock

/-- A version whose hypothesis literally says the inverse limit is infinite. -/
theorem for_infinite_limit (q : ℕ → ℕ) (hq : ∀ i, 0 < q i)
    (hd : ∀ {i j}, i ≤ j → q i ∣ q j) (hi : (Periods.compatible q hd).Infinite)
    (η : ℝ) (hη : 0 < η) (hu : η < 1/2) :
    let D : Periods := ⟨q,hq,(Periods.infinite_iff q hd hq).mp hi,hd⟩
    ∃ S, Conclusion.{0,v,w} D.clock η S :=
  inverseLimit _ η hη hu

end Witness.Submission
