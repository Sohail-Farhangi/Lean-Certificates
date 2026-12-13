module

public import Szemeredi.Density
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Strictness of the mixed property
An alternative realization of Example 3.4 on the additive group of integer triples.
Write C for the positive part of the graph z = x*y. Sums of two points
of C lie strictly below this graph. The x-axis supplies the first test list
and lines of slope x in the yz-plane supply the second lists.
-/
@[expose] public section
noncomputable section
open Set
namespace Szemeredi.Strict

abbrev Z3 := Multiplicative (ℤ × ℤ × ℤ)
instance z3_countable : Countable Z3 := inferInstanceAs (Countable (ℤ × ℤ × ℤ))
def pt (a b c : ℤ) : Z3 := Multiplicative.ofAdd (a,b,c)
def C : Set Z3 := {x | 0 < x.toAdd.1 ∧ 0 < x.toAdd.2.1 ∧
  x.toAdd.2.2 = x.toAdd.1 * x.toAdd.2.1}

theorem sum_free (x y : Z3) (hx : x ∈ C) (hy : y ∈ C) : x * y ∉ C := by
  obtain ⟨a,b,c⟩ := hx
  obtain ⟨d,e,f⟩ := hy
  intro h
  have he : x.toAdd.2.2 + y.toAdd.2.2 =
      (x.toAdd.1 + y.toAdd.1) * (x.toAdd.2.1 + y.toAdd.2.1) := h.2.2
  nlinarith [mul_pos a e, mul_pos d b]

theorem two : IPstar 2 Cᶜ := by
  rintro (_|⟨a,(_|⟨b,(_|⟨x,l⟩)⟩)⟩) hl <;> simp at hl
  by_cases ha : a ∈ C
  · by_cases hb : b ∈ C
    · exact ⟨a*b,⟨[a,b],List.Sublist.refl _,by simp,by simp⟩,sum_free a b ha hb⟩
    · exact ⟨b,⟨[b],List.sublist_cons_self _ _,by simp,by simp⟩,hb⟩
  · exact ⟨a,⟨[a], (List.nil_sublist _).cons_cons _, by simp,by simp⟩,ha⟩

theorem thick : dmp Cᶜ = 1 := by
  rw [dmp_one_iff]
  intro F
  obtain ⟨n,hn⟩ := (F.finite_toSet.image (fun x : Z3 => x.toAdd.1)).bddAbove
  refine ⟨pt (-n) 0 0, fun x hx hc => ?_⟩
  have hle : x.toAdd.1 ≤ n := hn ⟨x,hx,rfl⟩
  have hlt : 0 < x.toAdd.1 + -n := hc.1
  omega

theorem product_axis {x : Z3} (l : List Z3)
    (h : ∀ y ∈ l, y = x) : l.prod = x ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ', h a (by simp),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem linear (x y z : ℤ) (n : ℕ) :
    (pt x y z)^n = pt (n*x) (n*y) (n*z) := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ,ih]
    simp only [Nat.cast_succ,add_mul,one_mul]
    rfl

theorem not_mixed (r q : ℕ) (γ : ℝ) : ¬ Mixed 1 r q γ Cᶜ := by
  intro hm
  obtain ⟨h,⟨T,hs,hn,he⟩,hh,_,hi,_⟩ :=
    hm (List.replicate r (pt 1 0 0)) (List.length_replicate ..)
  subst h
  rw [List.length_map] at hh
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp hh
  have ht : t ≠ [] := hn t (by simp)
  have ht' : t.prod = pt t.length 0 0 := by
    rw [product_axis (x := pt 1 0 0) t (by
      intro y hy
      exact (List.mem_replicate.mp (hs.subset (by simpa using hy : y ∈ [t].flatten))).2),
      linear]
    simp
  obtain ⟨g,⟨l,hl,hne,rfl⟩,hg⟩ :=
    hi (List.replicate q (pt 0 1 t.length)) (List.length_replicate ..)
  have he' : t.prod ∈ fullFP ([t].map List.prod) :=
    mem_fullFP.mpr (Or.inr ⟨[t.prod],List.Sublist.refl _,by simp,by simp⟩)
  have hh' := hg _ he'
  rw [ht', product_axis (x := pt 0 1 t.length) l
    (fun y hy => (List.mem_replicate.mp (hl.subset hy)).2), linear] at hh'
  apply hh'
  change 0 < (t.length : ℤ) + l.length * 0 ∧ 0 < (0 : ℤ) + l.length * 1 ∧
    (0 : ℤ) + l.length * t.length = (t.length + (l.length : ℤ)*0) * (0 + (l.length : ℤ)*1)
  simp only [mul_zero,add_zero,zero_add,mul_one]
  exact ⟨Int.natCast_pos.mpr (List.length_pos_iff.mpr ht),
    Int.natCast_pos.mpr (List.length_pos_iff.mpr hne),mul_comm _ _⟩

theorem strictness : ∃ N : Set Z3, IPstar 2 N ∧ dmp N = 1 ∧
    ∀ r q : ℕ, ∀ γ : ℝ, ¬ Mixed 1 r q γ N :=
  ⟨Cᶜ, two, thick, not_mixed⟩

end Szemeredi.Strict
