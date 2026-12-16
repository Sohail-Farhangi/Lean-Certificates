module
public import Katznelson.CarryCuts

/-! Grouped digits. Follow records exact increments even inside a prefix, where higher digits may also be moving. -/
@[expose] public section
noncomputable section
namespace Katznelson.Carry
open Finset

def extent : List Place → ℤ
  | [] => 1
  | d::l => d.q * extent l

def Follow : List Place → ℤ → ℤ → Prop
  | [],_,_ => True
  | d::l,a,b => b%d.q = a%d.q+d.c ∧ Follow l (a/d.q) (b/d.q)

variable (l s : List Place)

theorem direct_for {a b : ℤ} (e : b = a+displacement l) (h : Direct l a) : Follow l a b := by
  induction l generalizing a b with
  | nil => trivial
  | cons d l ih =>
    rw [e,Follow]
    rw [Direct] at h
    exact ⟨h.1,ih h.2.1 h.2.2⟩

theorem span_add : extent (l++s) = extent l * extent s := by
  induction l with
  | nil => simp [extent]
  | cons d l ih => rw [List.cons_append,extent,ih,extent,mul_assoc]

theorem shift_add : displacement (l++s) = displacement l + extent l * displacement s := by
  induction l with
  | nil => simp [extent,displacement]
  | cons d l ih =>
    rw [List.cons_append,displacement,ih,displacement,extent]
    ring

theorem price_add (a : ℤ) : total (l++s) a = total l a + total s (a/extent l) := by
  induction l generalizing a with
  | nil => simp [extent,total]
  | cons d l ih =>
    rw [List.cons_append,total,ih,total,extent,Int.ediv_ediv_of_nonneg d.pos.le,add_assoc]

theorem follow_add {a b : ℤ} (h : Follow (l++s) a b) :
    Follow l a b ∧ Follow s (a/extent l) (b/extent l) := by
  induction l generalizing a b with
  | nil => simpa [Follow,extent] using h
  | cons d l ih =>
    rw [List.cons_append,Follow] at h
    obtain ⟨hu,hv⟩ := ih h.2
    rw [Follow,extent]
    rw [Int.ediv_ediv_of_nonneg d.pos.le,Int.ediv_ediv_of_nonneg d.pos.le] at hv
    exact ⟨⟨h.1,hu⟩,hv⟩

def concat (A : ℕ → List Place) : ℕ → List Place
  | 0 => []
  | n+1 => concat A n ++ A n

theorem follow_rank {A : ℕ → List Place} {a b : ℤ} {n : ℕ} (h : Follow (concat A n) a b)
    {t : ℕ} (ht : t < n) :
    Follow (A t) (a/extent (concat A t)) (b/extent (concat A t)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [concat] at h
    obtain ⟨h₁,h₂⟩ := follow_add _ _ h
    by_cases he : t = n
    · subst t; exact h₂
    exact ih h₁ (by omega)

end Katznelson.Carry
end
