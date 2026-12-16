module
public import Katznelson.Signs
public import Katznelson.WallFilter

@[expose] public section
noncomputable section
namespace Katznelson.Cubical
open Finset Hamming

open Classical
variable {r : ℕ} {ε a : ℝ} {f : Space r → Fin r → ℝ}

theorem flag_eq {u l : List (Space r)} (hc : Coherent a f l)
    (h : List.Sublist u l) (he : (seen a f u).card = (seen a f l).card) :
    flag a f u = flag a f l := by
  have hi := eq_of_subset_of_card_le (seen_mono h (a := a) (f := f)) he.ge
  unfold flag
  simp only [← hi]
  split
  · next hh =>
      let i := (seen a f u).min' hh
      have hk : (∃ x ∈ u, a ≤ f x i) ↔ ∃ x ∈ l, a ≤ f x i := by
        constructor
        · rintro ⟨x,hx,ht⟩
          exact ⟨x,h.subset hx,ht⟩
        intro hp
        apply (either_sign (min'_mem _ hh)).resolve_right
        rintro ⟨x,hx,ht⟩
        exact hc i hp ⟨x,h.subset hx,ht⟩
      exact if_congr hk rfl rfl
  rfl

theorem flag_add {l : List (Space r)} (hc : Coherent a f l) (hn : (seen a f l).Nonempty)
    (ho : ∀ x, f (-x) = -f x) (t : ZMod 2) :
    flag a f ((axis r).sh t l) = flag a f l + t := by
  by_cases ht : t = 0
  · simp [ht]
  have ht' : t = 1 := (show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) t ht
  unfold flag
  simp only [seen_flip ho,dite_eq_left hn]
  let i := (seen a f l).min' hn
  have hh : (∃ x ∈ (axis r).sh t l, a ≤ f x i) ↔ ¬ ∃ x ∈ l, a ≤ f x i := by
    constructor
    · rintro ⟨x,hx,h⟩ hpos
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      simp only [axis,ht,↓reduceIte,ho,Pi.neg_apply] at h
      exact hc i hpos ⟨y,hy,by linarith⟩
    intro h
    obtain ⟨x,hx,hl⟩ := (either_sign (min'_mem _ hn)).resolve_left h
    refine ⟨(axis r).S t x,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    simp only [axis,ht,↓reduceIte,ho,Pi.neg_apply]
    linarith
  change orient a f _ i = orient a f l i + t
  unfold orient
  simp only [hh]
  rw [ht']
  split_ifs <;> decide

theorem impossible (hr : 0 < r) (he : 0 < ε)
    (ho : ∀ x, f (-x) = -f x)
    (hp : ∀ x, Wall r x → ∃ i, a ≤ |f x i|)
    (hc : ∀ l, Cell r ε r l → Coherent a f l) : False := by
  have hne (l) (hl : Cell r ε r l) (hl' : 0 < l.length) : (seen a f l).Nonempty := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hl')
    obtain ⟨i,hi⟩ := hp x ((hl le_rfl).1 x hx)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,x,hx,hi⟩⟩
  refine Chart.impossible (filter r he) hr {
    b := flag a f
    rk := fun l => (seen a f l).card
    bound := fun h e => ⟨card_pos.mpr (hne _ h e),?_⟩
    mono := fun _ _ h => card_le_card (seen_mono h)
    same := fun hl _ => flag_eq (hc _ hl)
    eqv := fun hl e => flag_add (hc _ hl) (hne _ hl e) ho
    rank_inv := fun _ _ t => by rw [seen_flip ho] }
  exact (card_le_univ _).trans (Fintype.card_fin r).le

end Katznelson.Cubical
end
