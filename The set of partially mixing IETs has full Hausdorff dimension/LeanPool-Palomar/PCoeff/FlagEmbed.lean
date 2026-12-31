module

public import PCoeff.Flags

/-! # Recovering the suspension vector from the two flags -/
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


def Standard (p : Rows (Fin k)) :=
  p.Valid ∧ ∃ (a b : Fin k) (u v : List (Fin k)),
    a ≠ b ∧ p.top = a :: (u ++ [b]) ∧ p.bottom = b :: (v ++ [a])

theorem next_pos {u : List (Fin k)} (hn : (u++[j]).Nodup) (hi : i ∈ u++[j])
    (he : i ≠ j) : ∃ a, ∀ x : Fin k → ℝ, position (u++[j]) x a =
      position (u++[j]) x i + x i := by
  have hu : i ∈ u := (List.mem_append.mp hi).resolve_right (by simpa)
  obtain ⟨b,c,rfl,hb⟩ := List.eq_append_cons_of_mem hu
  rw [List.append_assoc,List.cons_append] at hn ⊢
  cases hc : c++[j] with
  | nil => simp at hc
  | cons a d =>
    rw [hc] at hn
    have ha : a ∉ b ++ [i] := by
      rw [← List.singleton_append (x:=i),← List.append_assoc] at hn
      exact fun h ↦ hn.disjoint h List.mem_cons_self
    refine ⟨a,fun x ↦ ?_⟩
    rw [position_at _ _ hb,← List.singleton_append (x:=i),← List.append_assoc,position_at _ _ ha]
    simp [spanLen]

theorem Standard.recover (h : Standard p) (i : Fin k) :
    (∃ j, ∀ x : Fin k → ℝ, x i = up p x j - up p x i) ∨ (∃ j, ∀ x : Fin k → ℝ, x i = dn p x i - dn p x j) := by
  obtain ⟨hp,a,b,u,v,he,ht,hb⟩ := h
  have hu := hp.1
  have hv := hp.2.1
  obtain ⟨hi,hi'⟩ := hp.2.2 i
  rw [ht] at hu hi
  rw [hb] at hv hi'
  by_cases h' : i = b
  · obtain ⟨j,hj⟩ := next_pos (u:=b::v) hv hi' (by rw [h']; exact he.symm)
    right
    refine ⟨j,fun x ↦ ?_⟩
    simp only [dn,hb]
    change x i = -position ((b::v)++[a]) x i - -position ((b::v)++[a]) x j
    rw [hj]
    ring
  obtain ⟨j,hj⟩ := next_pos (u:=a::u) hu hi h'
  left
  refine ⟨j,fun x ↦ ?_⟩
  simp only [up,ht]
  change x i = position ((a::u)++[b]) x j - position ((a::u)++[b]) x i
  rw [hj]
  ring

end Suspend

end PMix.Fixed
