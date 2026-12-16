module
public import Katznelson.Cone

@[expose] public section
noncomputable section
namespace Katznelson.Cubical
open Finset Hamming

variable {r k : ℕ} {ε : ℝ}

theorem wall_neg {x : Space r} (hx : Wall k x) : Wall k (-x) :=
  ⟨fun i => by simpa using hx.1 i,
    by obtain ⟨i,hi⟩ := hx.2.1; exact ⟨i,by simpa using hi⟩,
    fun j hj => by simp [hx.2.2 _ hj]⟩

theorem filter (r : ℕ) (hε : 0 < ε) : Filtration (axis r) (Cell r ε) where
  inc := by
    intro i j l hij hl hj
    obtain ⟨h,g⟩ := hl (hij.trans hj)
    refine ⟨fun x hx => ?_,fun x hx y hy t => (g x hx y hy t).trans ?_⟩
    · exact ⟨(h x hx).1,(h x hx).2.1,fun t ht => (h x hx).2.2 t (by omega)⟩
    gcongr
  face := fun h sub hi => ⟨fun x hx => (h hi).1 x (sub.subset hx),
    fun x hx y hy => (h hi).2 x (sub.subset hx) y (sub.subset hy)⟩
  inv := by
    intro i l h t hi
    by_cases ht : t = 0
    · subst t; simpa using h hi
    refine ⟨fun x hx => ?_,fun x hx y hy j => ?_⟩
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      simpa [axis,ht] using wall_neg ((h hi).1 u hu)
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    simp only [axis,ht,↓reduceIte,Pi.neg_apply,neg_sub_neg]
    exact (h hi).2 v hv u hu j
  contract := fun i => contract _ i hε
  base := by
    let x : Space r := fun i => if i.val = 0 then 1 else 0
    have hx : Wall 0 x := by
      refine ⟨fun j => ?_,⟨0,by simp [x]⟩,fun j hj => by simp only [x,ite_eq_right (ne_of_gt hj)]⟩
      unfold x
      split <;> norm_num
    exact ⟨x,fun _ => by simp [hx]⟩

end Katznelson.Cubical
end
