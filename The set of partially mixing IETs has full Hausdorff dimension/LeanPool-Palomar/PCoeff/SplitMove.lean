module

public import PCoeff.Reducible
public import PMix.Marker
public import PMix.Arena

/-! # A common initial alphabet persists under all right moves -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}


open PMix.Marker

theorem first_part (he : A ++ V = B ++ a :: W) (ha : a ∉ A) :
    ∃ u, B = A ++ u := by
  rcases le_total A.length B.length with h|h
  · obtain ⟨u,hu,_⟩ := cancel_long he.symm h
    exact ⟨u,hu⟩
  obtain ⟨u,hu,hh⟩ := cancel_long he h
  cases u with
  | nil => exact ⟨[],by simpa using hu.symm⟩
  | cons b u =>
    have hba := (List.cons.inj hh).1
    subst b
    exact False.elim (ha (hu.symm ▸ List.mem_append_right B List.mem_cons_self))

theorem orient_split (s : Side) (A B : List (Fin k)) :
    split (orient s A B) ↔ split ⟨A,B⟩ := by
  have h : ∀ U V : List (Fin k), split ⟨U,V⟩ → split ⟨V,U⟩ := by
    rintro U V ⟨a,b,c,d,hu,hv,ha,hc,hd,h⟩
    exact ⟨b,a,d,c,hv,hu,fun e ↦ ha (List.length_eq_zero_iff.mp (h.length_eq.trans (by rw [e]; rfl))),hd,hc,h.symm⟩
  cases s with
  | top => exact Iff.rfl
  | bottom => exact ⟨h _ _,h _ _⟩

theorem step_split (h : Step p e q) (hp : p.Valid) (hs : split p) : split q := by
  obtain ⟨_,u,v,w,_,_,rfl,rfl⟩ := h
  rw [orient_split] at hs ⊢
  obtain ⟨A,B,V,W,ht,hb,hA,hV,_,he⟩ := hs
  change u ++ [e.winner] = A ++ V at ht
  change v ++ e.winner :: (w++[e.loser]) = B ++ W at hb
  have hn := (hp.winning e.side).1
  rw [winning_orient,ht] at hn
  have h₁ : A.length ≤ u.length := by
    have hl := congrArg List.length ht
    simp only [List.length_append,List.length_singleton] at hl
    have hc : V.length ≠ 0 := fun e ↦ hV (List.length_eq_zero_iff.mp e)
    omega
  obtain ⟨b,_,he'⟩ := cancel_long ht h₁
  have ha : e.winner ∉ A := fun hm ↦ hn.disjoint hm (he'.symm ▸
    List.mem_append_right _ List.mem_cons_self)
  obtain ⟨b,hb'⟩ := first_part hb.symm (fun hm ↦ ha (he.mem_iff.mpr hm))
  exact ⟨A,B,V,b ++ e.winner :: e.loser :: w,ht,
    by simp only [hb',List.append_assoc],hA,hV,by simp,he⟩

theorem walk_split (h : Walk p l q) (hp : p.Valid) (hs : split p) : split q := by
  induction h with
  | nil => exact hs
  | cons he _ ih => exact ih (he.valid hp) (step_split he hp hs)

end Order

end PMix.Fixed
