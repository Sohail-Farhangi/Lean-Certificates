module
public import Katznelson.Cochain

/-! A directed prism turns a path of vertex maps into a cochain
homotopy. Locality refers to the union of *two consecutive* images,
not to the union of all images along the path. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p : ℕ}

def prism (u v : X → X) (f : Co X p) : Co X p
  | [] => 0
  | x::l => f (u x :: v x :: l.map v) - prism u v (front (u x) f) l

theorem prism_add (u v : X → X) (f g : Co X p) :
    prism u v (f+g) = prism u v f + prism u v g := by
  funext l
  induction l generalizing f g with
  | nil => simp [prism]
  | cons x l ih =>
    simp only [Pi.add_apply,prism,show front (u x) (f+g) = front (u x) f + front (u x) g from rfl]
    rw [ih,Pi.add_apply]
    abel

theorem prism_sub (u v : X → X) (f g : Co X p) :
    prism u v (f-g) = prism u v f - prism u v g := by
  rw [eq_sub_iff_add_eq,← prism_add,sub_add_cancel]

theorem front_prism (u v : X → X) (x : X) (f : Co X p) :
    front x (prism u v f) = pull v (front (v x) (front (u x) f)) -
      prism u v (front (u x) f) := by
  funext l
  rw [front,prism]
  rfl

theorem prism_identity (u v : X → X) (f : Co X p) (l : List X) :
    bd (prism u v f) l + prism u v (bd f) l = pull v f l - pull u f l := by
  induction l generalizing f with
  | nil => simp [prism,pull]
  | cons x l ih =>
    rw [bd_cons,front_prism,bd_sub,bd_pull,Pi.sub_apply,prism.eq_2 u v (bd f),
      front_bd,prism_sub,Pi.sub_apply,bd_cons,bd_cons]
    specialize ih (front (u x) f)
    simp only [pull, List.map_cons] at ih ⊢
    change _ - (_ - _) + (f _ - (front (u x) f (l.map v) - _) - (_ - _)) =
      _ - front (u x) f (l.map u)
    rw [show bd (prism u v (front (u x) f)) l =
      _ from eq_sub_of_add_eq ih]
    abel

theorem prism_zero (u v : X → X) (f : Co X p) (l : List X)
    (h : ∀ r : List X, r.length = l.length+1 →
      (∀ y ∈ r, ∃ x ∈ l, u x = y ∨ v x = y) → f r = 0) : prism u v f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [prism,h _ (by simp) ?_,ih _ ?_,sub_zero]
    · intro r hr he
      apply h _ (by simp [hr])
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨x,by simp,Or.inl rfl⟩
      obtain ⟨a,ha,hb⟩ := he y hy
      exact ⟨a,List.mem_cons_of_mem _ ha,hb⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨x,by simp,Or.inl rfl⟩
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨x,by simp,Or.inr rfl⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact ⟨a,List.mem_cons_of_mem _ ha,Or.inr rfl⟩

end Katznelson.Hamming
end
