module
public import Covers.ElevenCover
public import Katznelson.Literal

/-! Theorem D with the explicit eleven consecutive inverse images in the same system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised
open Paper Set MeasureTheory TopologicalSpace Filter Topology

theorem paperD_eleven (P : Set Profile) (hne : P.Nonempty) (hc : IsClosed P) :
    ∃ R : Set ℕ, 0 ∉ R ∧
      (∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
        [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] (T : Z ≃ₜ Z),
        (∀ x, Dense (Set.range (fun n : ℤ => (T ^ n) x))) →
        (∃ U, IsOpen U ∧ Set.Nonempty U ∧ missed T R U) →
          Nonempty (P ↪ ergodics T)) ∧
      ∃ Y : Binary, (∀ x, Dense (Set.range (fun n : ℤ => (shift Y ^ n) x))) ∧
        Nonempty (P ≃ₜ ergodics (shift Y)) ∧ Y.one.Nonempty ∧ missed (shift Y) R Y.one ∧
          (⋃ i : Fin 11, (shift Y : Y.states → Y.states)^[i.val] ⁻¹' Y.one) = univ := by
  obtain ⟨R,h0,hb,Y,ha,hcvr,hy⟩ := Eleven.Tempo.complete P hne hc
  refine ⟨R,h0,?_,Y,dense_orbits Y,?_,ha.1,misses h0 ha,?_⟩
  · intro Z _ _ _ _ _ _ T hm h
    rw [← boundary_eq]
    obtain ⟨U,ho,hn,hu⟩ := h
    exact hb (action T) ((minimal_iff T).mpr hm)
      (fun ht => (omitted h0).mpr hu (ht U ho hn))
  · rw [identifies] at hy
    exact hy
  · refine eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨i,hi⟩ := hcvr x
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [Set.mem_preimage,← at_nat,shift,recover]
    exact hi

end Katznelson.Revised
end
