module

public import PMix.Stage

/-! # Incidence and actual containment of floors in successive towers -/
@[expose] public section
noncomputable section
open Set
namespace PMix.Rauzy
variable {d : ℕ} {p q r : Rows (Fin d)} {l v : List (Arrow (Fin d))}
  {x y z : Fin d → ℝ} {i j : Fin d} {k : ℕ}

theorem visits_mem {w : List (Fin d)} (hv : visits w i ≠ 0) : i ∈ w := by
  induction w with
  | nil => exact (hv rfl).elim
  | cons a w ih =>
    by_cases he : a = i
    · simp [he]
    rw [visits_cons,ite_eq_right he,zero_add] at hv
    exact List.mem_cons_of_mem _ (ih hv)

theorem occurrence (hp : 0 < product ℝ v i j) : i ∈ itinerary v j := by
  apply visits_mem
  rw [itinerary_visits]
  intro he
  rw [← cast_product,he,Int.cast_zero] at hp
  exact lt_irrefl _ hp

theorem Walk.subfloor (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (g : Walk q v r) (gw : Widths v y z) (hm : 0 < product ℝ v i j)
    (hk : k < (itinerary l i).length) :
    ∃ a < (itinerary (l++v) j).length, level p r x z j a ⊆ level p q x y i k := by
  obtain ⟨m,hm,hi⟩ := List.mem_iff_getElem.mp (occurrence hm)
  refine ⟨k + (((itinerary v j).take m).flatMap (itinerary l)).length,?_,?_⟩
  · rw [itinerary_append]
    exact expanded_offset_lt hm (by rw [hi]; exact hk)
  rintro _ ⟨t,ht,rfl⟩
  have hq := h.valid hp
  have he := g.excursion hq gw ht
  have ht' := he.labels m hm
  rw [hi] at ht'
  have hs := (he.take hm.le).expand (f := itinerary l) (g.base_subset hq gw)
    (fun _ _ ha ↦ h.excursion hp hw ha)
  refine ⟨_,ht',?_⟩
  rw [Function.iterate_add_apply,hs.arrival]

end PMix.Rauzy
