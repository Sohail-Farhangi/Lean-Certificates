module

public import PMix.LevelMass

/-! # Two nested bases yield near returns in the original integer clock -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] [Fintype α] {p q r : Rows α}
  {x y z : α → ℝ} {l v : List (Arrow α)} {i j : α} {e : ℝ}

theorem Walk.nested (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (g : Walk p v r) (gw : Widths v x z) (hs : base z ⊆ piece q.top y i)
    (j : α) : (itinerary l i).length ≤ (itinerary v j).length := by
  have hz := (g.width_iff.mp gw).1
  have ht : position r.top z j ∈ piece r.top z j :=
    ⟨le_rfl,lt_add_of_pos_right _ (hz j)⟩
  obtain ⟨hu,hn,he,hv,_⟩ := (g.tower hp gw ht).1
  by_contra! hk
  apply (h.tower hp hw (hs hu)).1.2.2.2.2 _ hn hk
  rw [he]
  have hq := h.valid hp
  exact piece_subset_base hq.1 (fun a ↦ (hq.2.2 a).1) (h.width_iff.mp hw).1 i (hs hv)

theorem Walk.nested_mass (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (g : Walk p v r) (gw : Widths v x z) (hs : base z ⊆ piece q.top y i)
    (hx : ∑ a, x a = 1) (he : y i ≤ e) (j : α) :
    ((itinerary l i).length:ℝ) * z j ≤
      μ.real (nearSet (p.iet x) (itinerary v j).length e) := by
  have hl := h.nested hp hw g gw hs j
  apply paired_floor_mass (F := level p r x z j)
  · intro a ha b hb hab
    exact g.level_disjoint hp gw ((Finset.mem_range.mp ha).trans_le hl)
      ((Finset.mem_range.mp hb).trans_le hl) (by simpa using hab)
  · intro a ha
    obtain ⟨b,hb⟩ := g.level_interval hp gw (ha.trans_le hl)
    rw [hb]
    exact measurableSet_Ico
  · intro a ha
    exact (g.level_measure hp gw hx (ha.trans_le hl)).ge
  intro a ha t ht
  obtain ⟨u,hu,rfl⟩ := ht
  obtain ⟨h₁,_,h₂,h₃,_⟩ := (g.tower hp gw hu).1
  obtain ⟨b,hb⟩ := h.level_interval hp hw ha
  have hd : level p q x y i a ⊆ Ico b (b+e) := by
    rw [hb]
    exact Ico_subset_Ico le_rfl (add_le_add_right he _)
  refine ⟨b,hd ⟨u,hs h₁,rfl⟩,hd ⟨r.iet z u,hs h₃,?_⟩⟩
  rw [← h₂,← Function.iterate_add_apply,← Function.iterate_add_apply,add_comm]

end PMix.Rauzy
