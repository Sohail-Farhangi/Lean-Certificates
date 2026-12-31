module

public import PMix.RauzyInduction

/-!
# All floors of a finite Rauzy tower partition the old interval

Existence uses the offset of each expanded letter in the longer itinerary.
Uniqueness uses first return and injectivity of the old exchange. Both are
pointwise, including points whose orbits meet interval endpoints.
-/

@[expose] public section
noncomputable section
open Set
namespace PMix.Rauzy

variable {α : Type*} {T : ℝ → ℝ} {P : α → Set ℝ} {C : Set ℝ}
  {t u v : ℝ} {w : List α} {k m : ℕ}

theorem Excursion.take (h : Excursion T P C t w v) (hm : m ≤ w.length) :
    Excursion T P C t (w.take m) (T^[m] t) := by
  constructor
  · rw [List.length_take_of_le hm]
  · intro j hj
    rw [List.getElem_take]
    exact h.labels j (by rw [List.length_take_of_le hm] at hj; exact hj.trans_le hm)
  · intro j hj hj'
    rw [List.length_take_of_le hm] at hj'
    exact h.skip j hj (hj'.trans_le hm)

/-- The expanded letter at index m occupies a whole subword, starting
at the length of the expanded prefix. -/
theorem expanded_offset_lt {f : α → List α} (hm : m < w.length)
    (hk : k < (f w[m]).length) :
    k + ((w.take m).flatMap f).length < (w.flatMap f).length := by
  have he : w.flatMap f = (w.take m).flatMap f ++
      (f w[m] ++ (w.drop (m+1)).flatMap f) := by
    rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons hm, ← List.flatMap_append,
      List.take_append_drop]
  rw [he, List.length_append, List.length_append]
  omega

section Injection

variable [DecidableEq α] [Fintype α] {x y : α → ℝ} {p q : Rows α}
  {l : List (Arrow α)} {i j : α}

theorem Rows.Valid.iet_mapsTo (hp : p.Valid) (hx : ∀ j, 0 < x j) :
    MapsTo (p.iet x) (base x) (base x) := by
  intro t ht
  obtain ⟨_,hi⟩ := hp.top_cover ht
  exact hp.iet_mem hx hi

theorem Rows.Valid.iet_destination (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (ht : t ∈ piece p.top x i) : p.iet x t ∈ piece p.bottom x i := by
  rw [hp.iet_apply hx ht, piece, mem_Ico]
  rw [piece, mem_Ico] at ht
  constructor <;> linarith

theorem Rows.Valid.iet_injOn (hp : p.Valid) (hx : ∀ j, 0 < x j) :
    InjOn (p.iet x) (base x) := by
  intro u hu v hv he
  obtain ⟨i,hi⟩ := hp.top_cover hu
  obtain ⟨j,hj⟩ := hp.top_cover hv
  have he' := hp.iet_destination hx hi
  rw [he] at he'
  have hij := piece_unique hx he' (hp.iet_destination hx hj) (hp.2.2 i).2 (hp.2.2 j).2
  subst j
  rw [hp.iet_apply hx hi, hp.iet_apply hx hj] at he
  exact add_right_cancel he

/-- A point on any old floor is reached before the end of a final column. -/
theorem Walk.reach (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y) (ht : t ∈ base x) :
    ∃ i, ∃ k < (itinerary l i).length, t ∈ level p q x y i k := by
  induction h generalizing x t with
  | nil =>
    obtain ⟨i,hi⟩ := hp.top_cover ht
    exact ⟨i,0,itinerary_pos _ _,by rw [level_zero, ← hw.2]; exact hi⟩
  | @cons p q r e l he htail ih =>
    obtain ⟨z,hz,hrest⟩ := hw
    obtain ⟨⟨i,k⟩,⟨hk,⟨u,hu,rfl⟩⟩,_⟩ := (he.tiling hp hz t).mp ht
    have hq := he.valid hp
    have hu₀ := piece_subset_base hq.1 (fun a ↦ (hq.2.2 a).1) hrest.positive i hu
    obtain ⟨j,m,hm,v,hv,rfl⟩ := ih hq hrest hu₀
    have ht := htail.excursion hq hrest hv
    have hi := piece_unique hrest.positive hu (ht.labels m hm) (hq.2.2 i).1 (hq.2.2 _).1
    have hpref := (ht.take hm.le).expand (f := e.word) (htail.base_subset hq hrest)
      (fun _ _ ha ↦ he.excursion hp hz ha)
    refine ⟨j,k + (((itinerary l j).take m).flatMap e.word).length,?_,v,hv,?_⟩
    · rw [itinerary]
      exact expanded_offset_lt hm (by rw [← hi,Arrow.word_length]; exact hk)
    · rw [Function.iterate_add_apply, hpref.arrival]

/-- If two points in the induced base have equal images before their
respective first returns, neither elapsed time can exceed the other. -/
private theorem Walk.time_le (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hu : u ∈ piece q.top y i) (hv : v ∈ piece q.top y j)
    (hk : k < (itinerary l i).length) (he : (p.iet x)^[k] u = (p.iet x)^[m] v) : k ≤ m := by
  by_contra! hh
  have hq := h.valid hp
  have hy := (h.width_iff.mp hw).1
  have hs := piece_subset_base hq.1 (fun a ↦ (hq.2.2 a).1) hy
  have hd := h.base_subset hp hw
  have ht := hp.iet_mapsTo hw.positive
  have he' : (p.iet x)^[k-m] u = v := by
    apply (hp.iet_injOn hw.positive).iterate ht m
      (ht.iterate _ (hd (hs i hu))) (hd (hs j hv))
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hh.le, he]
  exact (h.excursion hp hw hu).skip (k-m) (by omega) (by omega) (he'.symm ▸ hs j hv)

/-- Exact tiling, with a unique pair (column, index in its return word). -/
theorem Walk.tiling (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y) (t : ℝ) :
    t ∈ base x ↔ ∃! a : α × ℕ,
      a.2 < (itinerary l a.1).length ∧ t ∈ level p q x y a.1 a.2 := by
  have hq := h.valid hp
  have hy := (h.width_iff.mp hw).1
  have hs := piece_subset_base hq.1 (fun a ↦ (hq.2.2 a).1) hy
  have hd := h.base_subset hp hw
  have hm := hp.iet_mapsTo hw.positive
  constructor
  · intro ht
    obtain ⟨i,k,hk,hu⟩ := h.reach hp hw ht
    refine ⟨(i,k),⟨hk,hu⟩,?_⟩
    rintro ⟨j,m⟩ ⟨h₀,v,hv,he⟩
    obtain ⟨u,hu,he'⟩ := hu
    have hvu := he.trans he'.symm
    have hmk : m = k :=
      le_antisymm (h.time_le hp hw hv hu h₀ hvu) (h.time_le hp hw hu hv hk hvu.symm)
    subst m
    have heq : v = u := (hp.iet_injOn hw.positive).iterate hm k
      (hd (hs j hv)) (hd (hs i hu)) hvu
    subst v
    exact Prod.ext (piece_unique hy hv hu (hq.2.2 j).1 (hq.2.2 i).1) rfl
  · rintro ⟨⟨i,k⟩,⟨_,u,hu,rfl⟩,_⟩
    exact hm.iterate k (hd (hs i hu))

end Injection
end PMix.Rauzy
