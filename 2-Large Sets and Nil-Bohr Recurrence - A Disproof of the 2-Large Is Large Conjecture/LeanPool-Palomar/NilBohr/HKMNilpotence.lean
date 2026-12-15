module

public import NilBohr.HKMMotions

/-!
# Nilpotence of the translation group

Restrict attention to cubes in dimension d+1. Taking the commutator of
two actions on faces gives an action on their intersection. Successive
commutators therefore act on a single vertex, and uniqueness makes that
action trivial.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology Filter TopologicalSpace Subgroup
open scoped commutatorElement

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {d : ℕ} {T : X ≃ₜ X}

namespace Motions

variable {H : FiniteOrder T d}

def restrictFace (s : Vertex (d+1)) (g : Motions H) (v : V (d+1) X) : V (d+1) X :=
  fun t => if s ⊆ t then g (v t) else v t

def level (H : FiniteOrder T d) (s : Vertex (d+1)) : Subgroup (Motions H) where
  carrier := {g |
    MapsTo (restrictFace s g) (Q T (Fin (d+1))) (Q T (Fin (d+1))) ∧
    MapsTo (restrictFace s g⁻¹) (Q T (Fin (d+1))) (Q T (Fin (d+1)))}
  one_mem' := by
    have h : restrictFace s (1 : Motions H) = id := by funext v t; simp [restrictFace]
    simp only [Set.mem_ofPred_eq,inv_one,h]
    exact ⟨mapsTo_id _,mapsTo_id _⟩
  inv_mem' := by rintro g ⟨hg,hg'⟩; exact ⟨hg',inv_inv g ▸ hg⟩
  mul_mem' := by
    have h (a b : Motions H) : restrictFace s (a*b) = restrictFace s a ∘ restrictFace s b := by
      funext v t
      by_cases hs : s ⊆ t <;> simp [restrictFace,hs]
    rintro g k ⟨hg,hg'⟩ ⟨hk,hk'⟩
    simp only [Set.mem_ofPred_eq,mul_inv_rev,h]
    exact ⟨hg.comp hk,hk'.comp hg'⟩

theorem level_singleton (i : Fin (d+1)) (g : Motions H) : g ∈ level H {i} := by
  have h (a : Motions H) (v : V (d+1) X) :
      restrictFace {i} a v = onFace a i true v := by
    funext s
    simp [restrictFace,onFace]
  exact ⟨fun v hv => (h g v).symm ▸ g.test.layer H i true _ hv,
    fun v hv => (h g⁻¹ v).symm ▸ (g⁻¹).test.layer H i true _ hv⟩

theorem level_commutator {s t : Vertex (d+1)} {g h : Motions H}
    (hg : g ∈ level H s) (hh : h ∈ level H t) :
    ⁅g,h⁆ ∈ level H (s ∪ t) := by
  have hmap {s t : Vertex (d+1)} {g h : Motions H}
      (hg : g ∈ level H s) (hh : h ∈ level H t) :
      MapsTo (restrictFace (s ∪ t) ⁅g,h⁆) (Q T (Fin (d+1))) (Q T (Fin (d+1))) := by
    intro v hv
    have he : restrictFace (s ∪ t) ⁅g,h⁆ v =
        restrictFace s g (restrictFace t h (restrictFace s g⁻¹ (restrictFace t h⁻¹ v))) := by
      funext r
      by_cases hs : s ⊆ r <;> by_cases ht : t ⊆ r <;>
        simp [restrictFace,Finset.union_subset_iff,hs,ht,commutatorElement_def]
    rw [he]
    exact hg.1 (hh.1 (hg.2 (hh.2 hv)))
  exact ⟨hmap hg hh,by rw [commutatorElement_inv,Finset.union_comm]; exact hmap hh hg⟩

theorem lower_bound (n : ℕ) (s : Vertex (d+1)) (hs : s.card = n+1) :
    (⊤ : Subgroup (Motions H)).lowerCentralSeries n ≤ level H s := by
  induction n generalizing s with
  | zero =>
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    exact fun g _ => level_singleton i g
  | succ n ih =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have ht : (s.erase i).card = n+1 := by rw [Finset.card_erase_of_mem hi]; omega
    have he : s.erase i ∪ {i} = s := by rw [Finset.union_comm,Finset.singleton_union,Finset.insert_erase hi]
    apply commutator_le.mpr
    intro a ha b _
    exact he ▸ level_commutator (ih _ ht ha) (level_singleton i b)

theorem lower_final (H : FiniteOrder T d) :
    (⊤ : Subgroup (Motions H)).lowerCentralSeries d = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  have hl := lower_bound d Finset.univ (by simp) hg
  apply mem_bot.mpr
  apply ext
  intro x
  have hq := hl.1 (constant_Q T x)
  have h := unique H.minimal H.order _ _ hq (constant_Q T x) (by
    intro s hs
    have hn : ¬ (Finset.univ : Vertex (d+1)) ⊆ s :=
      fun h => hs (Finset.Subset.antisymm (Finset.subset_univ _) h)
    simp [restrictFace,hn])
  simpa [restrictFace] using congrFun h Finset.univ

instance : Group.IsNilpotent (Motions H) :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨d,lower_final H⟩

end Motions

end NilBohr.HKM
