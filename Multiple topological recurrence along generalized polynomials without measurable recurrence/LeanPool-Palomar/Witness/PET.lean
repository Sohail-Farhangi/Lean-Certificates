module
public import Witness.Stage
/-! Polynomial exhaustion with a prescribed label, for any abelian group. -/
@[expose] public section
noncomputable section
namespace Witness
namespace PET
open Finset
variable {L G : Type} [AddCommGroup L] [AddCommGroup G]
  {g : Gauge L} {l : ℕ → L}

theorem finds_induction (graphs : Graphs g) (hl : Rich g l) (z : Multiset ℕ) :
    ∀ (w : Multiset (Tag G)), weight w = z → ∀ (s : Block) (P : Set (MapB G)),
      P.Finite → Covers s w P → Finds g l P s := by
  classical
  have wf : WellFounded (Multiset.IsDershowitzMannaLT (α := ℕ)) :=
    Multiset.wellFounded_isDershowitzMannaLT
  induction z using wf.induction with
  | h z ih =>
    intro w hw s P hP h
    rcases Set.eq_empty_or_nonempty P with rfl | hn
    · intro v δ hd C _ _
      obtain ⟨i,hi,ho⟩ := hl v δ hd s
      refine ⟨insert i s,subset_insert _ _,{0}, Set.finite_singleton _, fun c =>
        ⟨0,rfl,{i},by simp,⟨singleton_nonempty _, by simpa using hi, by simpa [lab] using ho⟩,?_⟩⟩
      simp [MonoAt]
    obtain ⟨u,hu⟩ := exhaust hP hn h
    have red : Reduced g l P s u := by
      intro t ht
      obtain ⟨v,hv,Q,hQ,hc,hs⟩ := hu t ht
      rw [hw] at hv
      exact ⟨Q,ih (weight v) hv v rfl t Q hQ hc,hs⟩
    apply red.close graphs hP
    intro p hp
    obtain ⟨_,_,hx⟩ := h p hp
    exact hx.1

theorem finds (graphs : Graphs g) (hl : Rich g l) (P : Set (MapB G))
    (s : Block) (hP : P.Finite) (h : ∀ p ∈ P, p ∅ = 0 ∧ ∃ d, Deg s d p) :
    Finds g l P s := by
  classical
  choose d hd using fun p : P => (h p.val p.property).2
  let _ := hP.fintype
  let f := fun p : P => (d p,p.val)
  let w := (univ : Finset P).val.map f
  apply finds_induction graphs hl (weight w) w rfl s P hP
  intro p hp
  let a : P := ⟨p,hp⟩
  refine ⟨f a,Multiset.mem_map.mpr ⟨a,mem_univ _,rfl⟩, (h p hp).1,
    (hd a).raise,?_⟩
  change Deg s (d a) (p - p)
  rw [sub_self]
  exact Deg.const 0
end PET

/-- The version used for infinite thinning. A finite set of possible
centers works for all colorings, by the stronger result PET.finds. -/
theorem polynomial_collision {L G C : Type} [AddCommGroup L] [AddCommGroup G]
    [Finite C] [Nonempty C] {g : Gauge L} {l : ℕ → L} (graphs : Graphs g)
    (hl : Rich g l) {P : Set (MapB G)} (hP : P.Finite)
    (s : Block) (h : ∀ p ∈ P, p ∅ = 0 ∧ ∃ d, Deg s d p)
    (v : L) {δ : ℝ} (hd : 0 < δ) (c : G → C) :
    ∃ E, RightBlock g l s v δ E ∧ ∃ x, PET.MonoAt P c x E := by
  obtain ⟨_,_,_,_,hX⟩ := PET.finds graphs hl P s hP h v δ hd C
  obtain ⟨x,_,E,_,he,hm⟩ := hX c
  exact ⟨E,he,x,hm⟩
end Witness
