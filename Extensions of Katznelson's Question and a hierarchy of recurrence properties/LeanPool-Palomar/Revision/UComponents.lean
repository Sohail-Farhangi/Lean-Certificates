module
public import Revision.UChart

/-! Countability of the time set transfers the conclusion from almost every component. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



theorem component_transfer {P : Process → Prop} {Y : Process} {R : Set ℕ}
    (h : ∀ Z, P Z → AdmissibleReturns R Z) (hy : ByComponents P Y) :
    AdmissibleReturns R Y := by
  obtain ⟨I,m,ρ,Z,p,hz,he⟩ := hy
  intro A ha k q hq l
  by_contra hn
  have hh : ∀ᵐ i ∂ρ, ∀ t : ℕ, t ∈ R → l < t →
      (Z i).μ ((p i).π ⁻¹' Y.Part A (Set.range q) t) = 0 := by
    apply ae_all_iff.mpr
    intro t
    by_cases h' : t ∈ R ∧ l < t
    · have hm := Y.measure_part ha (Set.finite_range q) t
      have h0 : Y.μ (Y.Part A (Set.range q) t) = 0 := by
        by_contra h0
        exact hn ⟨t,h'.1,h'.2,hm,pos_iff_ne_zero.mpr h0⟩
      exact ((he _ hm).mp h0).mono (fun _ e _ _ => e)
    exact Eventually.of_forall fun _ ht hl => (h' ⟨ht,hl⟩).elim
  apply ha.2.ne'
  apply (he A ha.1).mpr
  filter_upwards [hz,hh] with i hi h0
  by_contra hv
  obtain ⟨t,ht,hl,_,hp⟩ := h _ hi _ ⟨(p i).measurable ha.1,pos_iff_ne_zero.mpr hv⟩ k q hq l
  rw [(p i).pre_part] at hp
  exact hp.ne' (h0 t ht hl)

end Katznelson.Lifting
end
