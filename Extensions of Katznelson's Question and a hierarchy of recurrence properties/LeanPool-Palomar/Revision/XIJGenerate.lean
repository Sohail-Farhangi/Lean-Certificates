module
public import Revision.XI2Tower
public import Revision.YTTop

/-! Section 14.1. A separating sequence of factors generates the full Borel sigma algebra before completion. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Ordered
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : System X} {μ : ProbabilityMeasure X}
    {Y : ℕ → Type} [∀ i, TopologicalSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)] [∀ i, T2Space (Y i)]
    {S : ∀ i, System (Y i)} (π : ∀ i, Factor T (S i))

def transfer (h : T.ErgodicLaw μ) (i : ℕ) :
    Levels.Factor (measured h.1) (measured ((π i).ergodic h).1) :=
  ⟨(π i).f,⟨(π i).cont.measurable,rfl⟩,fun j => ae_of_all _ ((π i).intertwine j)⟩

theorem generates (h : T.ErgodicLaw μ)
    (sep : ∀ K L : Set X, IsCompact K → IsCompact L → Disjoint K L →
      ∃ i, ∀ x ∈ K, ∀ y ∈ L, (π i).f x ≠ (π i).f y) :
    Levels.Spans (transfer π h) := by
  have hl : (inferInstance : MeasurableSpace X) ≤
      MeasurableSpace.generateFrom (Levels.Early (transfer π h)) := by
    apply le_trans (BorelSpace.measurable_eq (α:=X)).le
    rw [borel_eq_generateFrom_isClosed]
    refine MeasurableSpace.generateFrom_le ?_
    intro K hk
    change IsClosed K at hk
    have eq : K = ⋂ i, (π i).f ⁻¹' ((π i).f '' K) := by
      ext y
      simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_image]
      refine ⟨fun hy i => ⟨y,hy,rfl⟩,fun hy => ?_⟩
      by_contra hn
      obtain ⟨i,hi⟩ := sep K {y} hk.isCompact isCompact_singleton
        (Set.disjoint_singleton_right.mpr hn)
      obtain ⟨x,hx,e⟩ := hy i
      exact hi x hx y rfl e
    rw [eq]
    apply MeasurableSet.iInter
    intro i
    have hm := (hk.isCompact.image (π i).cont).isClosed.measurableSet
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨i,(π i).cont.measurable hm,_,hm,EventuallyEq.rfl⟩
  exact fun A ha => ⟨A,hl _ ha,EventuallyEq.rfl⟩



omit [CompactSpace X] [∀ i, T2Space (Y i)] in
theorem up (h : T.ErgodicLaw μ) {i j : ℕ} (f : Y j → Y i)
    (hf : Measurable f) (he : ∀ x, f ((π j).f x) = (π i).f x) :
    Levels.Events (transfer π h) i ⊆ Levels.Events (transfer π h) j := by
  rintro U ⟨hu,V,hv,ev⟩
  refine ⟨hu,f ⁻¹' V,hf hv,?_⟩
  exact ev.trans (ae_of_all _ fun x => by
    change ((π i).f x ∈ V) = (f ((π j).f x) ∈ V)
    rw [he])

theorem generated_tower (h : T.ErgodicLaw μ)
    (hs : ∀ i, JoinedTower (measured ((π i).ergodic h).1))
    (hd : ∀ i j, ∃ k, (∃ f : Y k → Y i, Measurable f ∧ ∀ x, f ((π k).f x) = (π i).f x) ∧
      (∃ f : Y k → Y j, Measurable f ∧ ∀ x, f ((π k).f x) = (π j).f x))
    (sep : ∀ K L : Set X, IsCompact K → IsCompact L → Disjoint K L →
      ∃ i, ∀ x ∈ K, ∀ y ∈ L, (π i).f x ≠ (π i).f y) :
    JoinedTower (measured h.1) := by
  refine .limit _ hs (transfer π h) ?_ (generates π h sep)
  intro i j
  obtain ⟨k,⟨f,hf,he⟩,g,hg,hk⟩ := hd i j
  exact ⟨k,up π h f hf he,up π h g hg hk⟩

end Katznelson.Lifting.Ordered
end
