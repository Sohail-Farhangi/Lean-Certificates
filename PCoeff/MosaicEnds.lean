module

public import PCoeff.EdgeCycle
public import PCoeff.TourMiddle

/-! # Removing the first or last letter of a marked path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}


theorem atom_vec (i : Fin k) : vector [i] = atom i := by
  funext j
  simp [vector,visits,atom,eq_comm]

theorem first_letter (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : a ∈ piece p.top x i) (he : p.iet x a ≠ b) :
    Match p x (v + atom i) a b ↔ Match p x v (p.iet x a) b := by
  constructor
  · rintro ⟨u,hu,hf,hm⟩
    cases u with
    | nil => contradiction
    | cons j u =>
      rw [follows] at hf
      have hij := piece_unique hx ha hf.1 (hp.2.2 i).1 (hp.2.2 j).1
      subst j
      refine ⟨u,?_,hf.2,?_⟩
      · intro hu'
        subst u
        exact he hf.2
      rwa [cons_vector,atom_vec,add_comm (atom i),add_sub_add_right_eq_sub] at hm
  rintro ⟨u,_,hf,hm⟩
  refine ⟨i::u,by simp,⟨ha,hf⟩,?_⟩
  rwa [cons_vector,atom_vec,add_comm (atom i),add_sub_add_right_eq_sub]

theorem last_letter (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hb : b ∈ piece p.top x i) (he : a ≠ b) :
    Match p x (v + atom i) a (p.iet x b) ↔ Match p x v a b := by
  constructor
  · rintro ⟨u,hu,hf,hm⟩
    induction u using List.reverseRecOn with
    | nil => contradiction
    | append_singleton u j _ =>
      obtain ⟨t,ht,hj,he'⟩ := take_last hf
      obtain ⟨hij,ht'⟩ := unique_pre hp hx hj hb he'
      subst j; subst t
      refine ⟨u,?_,ht,?_⟩
      · intro hu'
        subst u
        exact he ht
      rwa [append_vector,atom_vec,add_sub_add_right_eq_sub] at hm
  rintro ⟨u,_,hf,hm⟩
  refine ⟨u++[i],by simp,follow_add hf ?_,?_⟩
  · rw [follows,follows]; exact ⟨hb,rfl⟩
  rwa [append_vector,atom_vec,add_sub_add_right_eq_sub]

end Mosaic

end PMix.Fixed
