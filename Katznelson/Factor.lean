module
public import Katznelson.Ergodic
public import Katznelson.Minimal

/-! Factor maps, pushforwards and ergodic lifts. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Topology Set TopologicalSpace Function Filter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : System X} {S : System Y}

structure Factor (T : System X) (S : System Y) where
  f : X → Y
  cont : Continuous f
  onto : Surjective f
  intertwine : ∀ j, Semiconj f (T j) (S j)

namespace Factor
variable (π : Factor T S)

include π in
theorem minimal (h : T.Minimal) : S.Minimal := by
  intro y V hv hn
  obtain ⟨x,rfl⟩ := π.onto y
  obtain ⟨z,hz⟩ := hn
  obtain ⟨w,rfl⟩ := π.onto z
  obtain ⟨j,hj⟩ := h x _ (hv.preimage π.cont) ⟨w,hz⟩
  exact ⟨j,by rw [← π.intertwine j x]; exact hj⟩

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem map_power (μ : ProbabilityMeasure X) (j : ℤ) :
    (μ.map (T j)).map π.f = (μ.map π.f).map (S j) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map π.cont.measurable (T.cont _).measurable,
    Measure.map_map (S.cont _).measurable π.cont.measurable,
    show π.f ∘ T j = S j ∘ π.f from funext (π.intertwine _)]

theorem invariant {μ : ProbabilityMeasure X} (hi : T.InvariantLaw μ) :
    S.InvariantLaw (μ.map π.f) := by
  intro j
  refine ⟨(S.cont _).measurable,?_⟩
  have h := π.map_power μ j
  rw [show μ.map (T j) = μ from ProbabilityMeasure.toMeasure_injective (hi j).map_eq] at h
  exact congrArg ProbabilityMeasure.toMeasure h.symm

theorem ergodic {μ : ProbabilityMeasure X} (he : T.ErgodicLaw μ) :
    S.ErgodicLaw (μ.map π.f) := by
  have h : MeasurePreserving π.f (μ : Measure X) (μ.map π.f) := ⟨π.cont.measurable,rfl⟩
  exact System.ergodic_iff.mpr
    (h.ergodic_of_ergodic_semiconj he.generator (S.cont _).measurable (π.intertwine 1))

variable [CompactSpace X] [MetrizableSpace X] [MetrizableSpace Y]

theorem lift_invariant {ν : ProbabilityMeasure Y} (hi : S.InvariantLaw ν) :
    ∃ μ, T.InvariantLaw μ ∧ μ.map π.f = ν := by
  obtain ⟨ρ,hρ⟩ := lift_law π.cont π.onto ν
  obtain ⟨μ,hμ,φ,_,ht⟩ := T.weak_limit (fun _ => ρ)
  refine ⟨μ,hμ,?_⟩
  have he (n : ℕ) : (T.translates ρ n).map π.f = ν := by
    rw [System.translates,π.map_power,hρ]
    exact ProbabilityMeasure.toMeasure_injective (hi n).map_eq
  have ha (n : ℕ) : (T.orbitLaw ρ n).map π.f = ν := by
    rw [System.orbitLaw,mix_map _ _ π.cont.measurable]
    simp_rw [he]
    exact mix_const _ _
  have hp := ((ProbabilityMeasure.continuous_map π.cont).tendsto μ).comp ht
  exact tendsto_nhds_unique hp
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (ha (φ n)).symm))

theorem lift_ergodic {ν : ProbabilityMeasure Y} (he : S.ErgodicLaw ν) :
    ∃ μ, T.ErgodicLaw μ ∧ μ.map π.f = ν := by
  let K := {μ | T.InvariantLaw μ} ∩ {μ : ProbabilityMeasure X | μ.map π.f = ν}
  have hc : IsCompact K := (T.law_closed.inter (isClosed_eq
    (ProbabilityMeasure.continuous_map π.cont) continuous_const)).isCompact
  have hn : K.Nonempty := π.lift_invariant he.1
  have hr (μ : ProbabilityMeasure X) (h : μ ∈ K) (A : Set X)
      (hp : (μ : Measure X) A ≠ 0) (ha : MeasurableSet A)
      (hi : ∀ j, (T j) ⁻¹' A =ᵐ[(μ : Measure X)] A) : restrictedLaw μ A hp ∈ K := by
    have h₁ : T.InvariantLaw (restrictedLaw μ A hp) :=
      fun j => restrictedLaw_preserving hp ha (h.1 j) (hi j)
    refine ⟨h₁,he.eq_of_ac (π.invariant h₁) ?_⟩
    have hν : μ.map π.f = ν := h.2
    rw [← hν,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
    exact Measure.AbsolutelyContinuous.map ProbabilityTheory.cond_absolutelyContinuous
      π.cont.measurable
  obtain ⟨μ,hμ,he'⟩ := T.select_ergodic K hc hn (fun _ h => h.1) hr
  exact ⟨μ,he',hμ.2⟩

include π in
theorem boundary_embedding : Nonempty (S.Boundary ↪ T.Boundary) := by
  choose lift hl hp using fun ν : S.Boundary =>
    π.lift_ergodic (ν := ν.val) ν.property
  refine ⟨⟨fun ν => ⟨lift ν,hl ν⟩,?_⟩⟩
  intro ν ρ he
  have he' : lift ν = lift ρ := congrArg Subtype.val he
  exact Subtype.ext ((hp ν).symm.trans ((congrArg (fun μ => μ.map π.f) he').trans (hp ρ)))

end Factor
end Katznelson
end
