module

public import PMix.Raw

/-! # Distinct competing Rauzy arrows cannot both occur at a width -/
@[expose] public section
noncomputable section
open Matrix Set
open scoped Matrix
namespace PMix.Rauzy
variable {α : Type*} {p q r : Rows α} {e f : Arrow α}

theorem Step.present (h : Step p e q) :
    ∃ A B, p = orient e.side (A ++ [e.winner]) (B ++ [e.loser]) := by
  obtain ⟨_,A,B,C,_,_,rfl,_⟩ := h
  exact ⟨A,B ++ e.winner :: C,by simp [List.append_assoc]⟩

theorem Step.other (h : Step p e q) (g : Step p f r) (hne : e.side ≠ f.side) :
    e.winner = f.loser ∧ e.loser = f.winner := by
  obtain ⟨A,B,hp⟩ := h.present
  obtain ⟨C,D,hq⟩ := g.present
  have hh := hp.symm.trans hq
  cases he : e.side <;> cases hf : f.side <;>
    simp only [he,hf,orient,Rows.mk.injEq,ne_eq,not_true_eq_false] at hh hne
  · exact ⟨last_eq hh.1,last_eq hh.2⟩
  · exact ⟨last_eq hh.2,last_eq hh.1⟩

variable {x y z : α → ℝ}

theorem Step.agree (h : Step p e q) (g : Step p f r)
    (hx : WidthStep e x y) (hy : WidthStep f x z) :
    e = f ∧ q = r ∧ y = z := by
  have hs : e.side = f.side := by
    by_contra hn
    obtain ⟨hw,hl⟩ := h.other g hn
    have ha := hx.2.1
    rw [hw,hl] at ha
    exact ha.not_gt hy.2.1
  obtain ⟨rfl,rfl⟩ := h.unique g hs
  refine ⟨rfl,rfl,?_⟩
  funext i
  rcases eq_or_ne i e.winner with he|he
  · rw [he,hx.2.2.1,hy.2.2.1]
  · rw [hx.2.2.2 _ he,hy.2.2.2 _ he]

variable {l v : List (Arrow α)}

theorem Walk.rest (h : Walk p l q) (g : Walk p v r)
    (hu : Widths l x y) (hv : Widths v x z) (hn : l.length ≤ v.length) :
    ∃ w, v = l ++ w ∧ Walk q w r := by
  induction h generalizing v x with
  | nil => exact ⟨_,rfl,g⟩
  | cons he _ ih =>
    cases g with
    | nil => simp at hn
    | cons hf hg =>
      obtain ⟨a,ha,ht⟩ := hu
      obtain ⟨b,hb,hu⟩ := hv
      obtain ⟨rfl,rfl,rfl⟩ := he.agree hf ha hb
      obtain ⟨w,rfl,hw⟩ := ih hg ht hu (Nat.le_of_succ_le_succ hn)
      exact ⟨_,rfl,hw⟩

section
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))} {x : Fin k → ℝ}

theorem Walk.raw_rest (h : Walk p l q) (g : Walk p v r)
    (hu : x ∈ raw l) (hv : x ∈ raw v) (hn : l.length ≤ v.length) :
    ∃ w, v = l ++ w ∧ Walk q w r :=
  h.rest g (h.mem_raw.mp hu).choose_spec (g.mem_raw.mp hv).choose_spec hn

theorem Walk.raw_prefix (g : Walk q v r) (hx : x ∈ raw (l ++ v)) :
    x ∈ raw l := by
  rw [raw_append] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨y,(g.mem_raw.mp hy).choose_spec.positive,rfl⟩

end
end PMix.Rauzy
