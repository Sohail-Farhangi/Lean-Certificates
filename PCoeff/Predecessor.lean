module

public import PCoeff.Undo

/-! # Uniqueness of a Rauzy predecessor with prescribed winning side -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


theorem predecessor (g : Step p e r) (h : Step q f r) (hs : e.side = f.side) :
    e = f ∧ p = q := by
  obtain ⟨s,w,z⟩ := e
  obtain ⟨s',w',z'⟩ := f
  change s = s' at hs
  subst s'
  obtain ⟨he,a,b,c,hb,hc,rfl,rfl⟩ := g
  obtain ⟨_,a',b',c',_,_,rfl,hr⟩ := h
  change orient s (a ++ [w]) (b ++ w :: z :: c) =
    orient s (a' ++ [w']) (b' ++ w' :: z' :: c') at hr
  obtain ⟨h₁,h₂⟩ := orient_inj hr
  obtain ⟨rfl, hw⟩ := List.append_inj' h₁ rfl
  have : w = w' := (List.cons.inj hw).1
  subst w'
  have h₃ : w ∉ z::c := by
    simp only [List.mem_cons,not_or]
    exact ⟨he,hc⟩
  obtain ⟨rfl,_,hh⟩ := (List.append_cons_inj_of_notMem hb h₃).mp h₂
  obtain ⟨rfl,rfl⟩ := List.cons.inj hh
  exact ⟨rfl,rfl⟩

theorem reverse_split (h : Walk p (l++v) r) : ∃ q, Walk p l q ∧ Walk q v r := by
  induction l generalizing p with
  | nil => exact ⟨_,.nil _,h⟩
  | cons e l ih =>
    cases h with
    | cons he hh =>
      obtain ⟨q,hq,h'⟩ := ih hh
      exact ⟨q,.cons he hq,h'⟩

end Suspend

end PMix.Fixed
