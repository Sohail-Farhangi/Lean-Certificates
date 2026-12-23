module
public import Witness.Pivot
/-! The same pivot works for every finite set of old indices. -/
@[expose] public section
namespace Witness.PET
open Finset

variable {G : Type} [AddCommGroup G] {s : Block} {w : Multiset (Tag G)} {P : Set (MapB G)}

theorem exhaust (hP : P.Finite) (hne : P.Nonempty) (h : Covers s w P) :
    ∃ u : MapB G, ∀ t : Block, s ⊆ t →
      ∃ v : Multiset (Tag G), Multiset.IsDershowitzMannaLT (weight v) (weight w) ∧
      ∃ Q : Set (MapB G), Q.Finite ∧ Covers t v Q ∧
      ∀ p ∈ P, ∀ D ⊆ t, Disjoint D s →
        shift u p D ∈ Q ∨ ∀ E, Disjoint E t → shift u p D E = 0 := by
  classical
  obtain ⟨u,b,hb,hu,hmin⟩ := h.pivot hne
  obtain ⟨z,rfl⟩ := Multiset.exists_cons_of_mem hb
  refine ⟨u,?_⟩
  intro t ht
  let U := Set.image2 (shift u) P {D ∈ (↑t.powerset : Set Block) | Disjoint D s}
  have hU : U.Finite := hP.image2 _ ((finite_toSet t.powerset).subset fun _ hx => hx.1)
  let Q := {q ∈ U | ¬ Deg t 0 q}
  have hQ : Q.Finite := hU.subset (fun _ hx => hx.1)
  let k := fun q : MapB G => (b.1 - 1, q)
  let y := if b.1 = 0 then (0 : Multiset (Tag G)) else hQ.toFinset.val.map k
  have less : ∀ a ∈ y, a.1 < b.1 := by
    intro a ha
    unfold y at ha
    split at ha
    · simp at ha
    · obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp ha
      simp only [k]
      omega
  refine ⟨z.map (move u) + y, lighter z b u y less, Q, hQ, ?_, ?_⟩
  · intro q hq
    obtain ⟨p,hp,D,hD,rfl⟩ := hq.1
    have hd : D ⊆ t := mem_powerset.mp hD.1
    obtain ⟨a,ha,hc⟩ := h p hp
    have hle := hmin p hp a ha hc
    have hds := hD.2
    · rcases Multiset.mem_cons.mp ha with ha' | ha
      · subst a
        have hx := shift_pivot ht hd hds hu hc
        have hn : b.1 ≠ 0 := by
          intro e
          rw [e] at hx
          exact hq.2 hx
        refine ⟨k (shift u p D),Multiset.mem_add.mpr (.inr ?_),shift_zero hu.1,?_,?_⟩
        · simp only [y, hn, ite_false]
          exact Multiset.mem_map.mpr ⟨_, hQ.mem_toFinset.mpr hq,rfl⟩
        · simpa [k,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)] using hx
        · simp only [k,sub_self]
          exact Deg.const 0
      · exact ⟨move u a,Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨a,ha,rfl⟩)),
          shift_other ht hd hds hu hc hle⟩
  · intro p hp D hD hd
    by_cases he : Deg t 0 (shift u p D)
    · exact .inr fun E hE => (he E hE).trans (shift_zero hu.1)
    · exact .inl ⟨⟨p,hp,D,⟨mem_powerset.mpr hD,hd⟩,rfl⟩,he⟩

end Witness.PET
