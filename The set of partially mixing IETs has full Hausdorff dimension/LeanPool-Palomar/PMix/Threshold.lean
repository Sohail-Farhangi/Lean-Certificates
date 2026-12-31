module

public import PMix.RauzyTiling

/-! # A connection would give a nonconstant staircase with letterwise increments -/
@[expose] public section
noncomputable section
open Set
namespace PMix.Rauzy

def threshold (a t : ℝ) : ℝ := if a ≤ t then 1 else 0

variable {d : ℕ} {p : Rows (Fin d)} {x : Fin d → ℝ} {a b c t u : ℝ} {i : Fin d}

theorem threshold_eq (ht : t ∈ Ico a b) (hu : u ∈ Ico a b)
    (hc : c ∈ Ico a b → c = a) : threshold c t = threshold c u := by
  have h (y : ℝ) (hy : y ∈ Ico a b) : c ≤ y ↔ c ≤ a := by
    refine ⟨fun hcy ↦ ?_,fun h ↦ h.trans hy.1⟩
    exact (lt_or_ge c a).elim (fun h ↦ h.le) fun h ↦ (hc ⟨h,hcy.trans_lt hy.2⟩).le
  simp only [threshold,h _ ht,h _ hu]

theorem threshold_fixed {l : List (Fin d)} (hl : ∀ i, i ∈ l) (hx : ∀ j, 0 < x j)
    (ht : t ∈ piece l x i) (hu : u ∈ piece l x i)
    (hc : ∃ j, c = position l x j) : threshold c t = threshold c u := by
  obtain ⟨j,rfl⟩ := hc
  apply threshold_eq ht hu
  intro hm
  have he : i = j := piece_unique hx hm ⟨le_rfl,lt_add_of_pos_right _ (hx j)⟩ (hl i) (hl j)
  rw [he]

theorem Rows.Valid.destination (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (ht : t ∈ piece p.top x i) : p.iet x t ∈ piece p.bottom x i := by
  rw [hp.iet_apply hx ht,piece,mem_Ico]
  constructor <;> linarith only [ht.1,ht.2]

theorem Rows.Valid.threshold_change (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (ht : t ∈ piece p.top x i) (hu : u ∈ piece p.top x i) (hc : c ∈ base x) :
    threshold (p.iet x c) (p.iet x t) - threshold c t =
      threshold (p.iet x c) (p.iet x u) - threshold c u := by
  obtain ⟨j,hj⟩ := hp.top_cover hc
  by_cases he : i = j
  · subst j
    rw [hp.iet_apply hx hj,hp.iet_apply hx ht,hp.iet_apply hx hu]
    simp only [threshold,add_le_add_iff_right,sub_self]
  have h₁ := threshold_eq ht hu (c:=c) (fun h ↦
    (he (piece_unique hx h hj (hp.2.2 i).1 (hp.2.2 j).1)).elim)
  have h₂ := threshold_eq (hp.destination hx ht) (hp.destination hx hu) (c:=p.iet x c)
    (fun h ↦ (he (piece_unique hx h (hp.destination hx hj)
      (hp.2.2 i).2 (hp.2.2 j).2)).elim)
  rw [h₁,h₂]

end PMix.Rauzy
