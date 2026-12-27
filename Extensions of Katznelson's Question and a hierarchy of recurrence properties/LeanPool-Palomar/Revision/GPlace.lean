module
public import Revision.GNet
public import Revision.TFinish
public import Revision.Placed

/-! The two tower constructions meet all centered phase tests with a prescribed motion. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


open Hull Hull.Motion Stack ZeroCase

def Place {G : Type} [Group G] [TopologicalSpace G] (T d : G) :=
  ∀ U ∈ 𝓝 d, ∀ L : ℕ, NilBohrRecurrent {t | L < t ∧ T^t ∈ U}

theorem Place.phase_hit {G : Type} [Group G] [TopologicalSpace G] {T d : G}
    (hp : Place T d) {U : Set G} (hu : U ∈ 𝓝 d) (L : ℕ)
    {P : ℤ → Prop} (hP : Witness.Near P) :
    ∃ t : ℕ, L < t ∧ T ^ t ∈ U ∧ P t := by
  obtain ⟨t,_,⟨ht,hu⟩,hh⟩ := realizes (hp U hu L) hP
  exact ⟨t,ht,hu,hh⟩

theorem base_placement {n : ℕ} {c : State n} (h : Loaded c) (i : Fin n) (d : Token) :
    Place c.1 (c.2 (i,d)) := by
  intro U hu L m hm Q ε he
  let b := max m (Finset.univ.sup fun i => complexity (Q i))
  obtain ⟨S,_,⟨δ,_,hδ,hS⟩,hh⟩ := h.bottom i d b L he hu
  obtain ⟨t,ht,h'⟩ := hS m hm (le_max_left _ _) Q (fun j =>
    (Finset.le_sup (f := fun l => complexity (Q l)) (mem_univ j)).trans (le_max_right _ _))
  exact ⟨t,(Nat.zero_le L).trans_lt (hh t ht).1,hh t ht,fun j => (h' j).trans hδ⟩

theorem zero_placement {X : Set Ω} [CompactSpace X] (C : ZeroCase.Record X) :
    Place (go C.T 1) (go C.T 1) := by
  classical
  intro U hu L m hm Q ε he
  let b := max m (Finset.univ.sup fun i => complexity (Q i))
  have h (i : ℕ) : ∃ t ∈ C.D i, b ≤ i → ∀ j, integerDistance ((Q j).eval t) < ZeroCase.err i := by
    by_cases hi : b ≤ i
    · have hb := hi.trans (Nat.le_succ _)
      obtain ⟨t,ht,h'⟩ := C.hits i m hm ((le_max_left _ _).trans hb) Q (fun j =>
        (Finset.le_sup (f := fun l => complexity (Q l)) (mem_univ j)).trans
        ((le_max_right _ _).trans hb))
      exact ⟨t,ht,fun _ => h'⟩
    obtain ⟨t,ht⟩ := C.has i
    exact ⟨t,ht,fun h => (hi h).elim⟩
  choose d hd hh using h
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := (((C.powers hd).eventually hu).and
    ((eventually_ge_atTop L).and ((eventually_ge_atTop b).and
      (err_small.eventually (gt_mem_nhds he))))).exists
  have hp := h₂.trans_lt (C.late _ _ (hd i))
  exact ⟨d i,(Nat.zero_le _).trans_lt hp,⟨hp,h₁⟩,fun j => (hh i h₃ j).trans h₄⟩

end Katznelson.Expressions
end
