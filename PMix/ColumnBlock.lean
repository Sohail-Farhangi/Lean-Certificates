module

public import PMix.Chain

/-! # The physical block containing a given later floor -/
@[expose] public section
noncomputable section
open PMix.Rauzy
namespace PMix.Columns

theorem block {A : Type*} (f : A → List A) {w : List A} {v : ℕ}
    (hv : v < (w.flatMap f).length) :
    ∃ j : ℕ, ∃ hj : j < w.length, ∃ t < (f w[j]).length,
      v = ((w.take j).flatMap f).length + t := by
  induction w generalizing v with
  | nil => simp at hv
  | cons a w ih =>
    rw [List.flatMap_cons,List.length_append] at hv
    by_cases h : v < (f a).length
    · exact ⟨0,by simp,v,h,by simp⟩
    obtain ⟨j,hj,t,ht,he⟩ := ih (v:=v-(f a).length) (by omega)
    refine ⟨j+1,by simpa using hj,t,by simpa using ht,?_⟩
    rw [List.take_succ_cons,List.flatMap_cons,List.length_append]
    omega

end PMix.Columns

namespace PMix.Rauzy

variable {d : ℕ} {p q r : Rows (Fin d)} {l v : List (Arrow (Fin d))}
  {x y z : Fin d → ℝ} {j : Fin d} {k : ℕ}

theorem Walk.full_block (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (g : Walk q v r) (gw : Widths v y z) (hk : k < (itinerary (l++v) j).length) :
    ∃ u i, u ≤ k ∧ k < u + (itinerary l i).length ∧
      u + (itinerary l i).length ≤ (itinerary (l++v) j).length ∧
      ∀ t < (itinerary l i).length, level p r x z j (u+t) ⊆ level p q x y i t := by
  rw [itinerary_append] at hk ⊢
  obtain ⟨m,hm,t,ht,he⟩ := Columns.block _ hk
  let i := (itinerary v j)[m]
  let u := (((itinerary v j).take m).flatMap (itinerary l)).length
  have hle : u + (itinerary l i).length ≤ ((itinerary v j).flatMap (itinerary l)).length := by
    have hh := itinerary_pos l i
    have hc : (itinerary l i).length-1 + u < ((itinerary v j).flatMap (itinerary l)).length :=
      expanded_offset_lt hm (by change (itinerary l i).length - 1 < (itinerary l i).length; omega)
    omega
  refine ⟨u,i,he.symm ▸ Nat.le_add_right _ _,he.trans_lt (Nat.add_lt_add_left ht _),hle,?_⟩
  rintro t' _ _ ⟨b,hb,rfl⟩
  have hq := h.valid hp
  have hall := g.excursion hq gw hb
  have hs := (hall.take hm.le).expand (f := itinerary l) (g.base_subset hq gw)
    (fun _ _ ha ↦ h.excursion hp hw ha)
  refine ⟨_,hall.labels m hm,?_⟩
  rw [Nat.add_comm u t', Function.iterate_add_apply,hs.arrival]

end PMix.Rauzy
