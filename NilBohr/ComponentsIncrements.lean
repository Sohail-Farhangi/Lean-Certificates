module

public import NilBohr.ComponentsPolynomial

/-!
# Bounded increments and the upper central series

Write Zₙ for the n-th term of the upper central series. Suppose
F has bounded increments on the left and is additive on the right by
every element of Zₙ. Translating F on the right by h in Zₙ₊₁ and
renormalizing at 1 preserves all existing right additivity laws,
including their values. Indeed, F turns the conjugates h⁻ʲ a hʲ
of each such element into a bounded affine sequence in j, by induction
on the central level of a.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components.Increments

open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G]

def Bound (F B : G → ℝ) := ∀ x y, |F (x * y) - F y| ≤ B x

def Stable (F : G → ℝ) (a : G) := ∀ x, F (x * a) = F x + F a

theorem Stable.mul {F : G → ℝ} {a b : G} (ha : Stable F a) (hb : Stable F b) :
    Stable F (a*b) := by
  intro x
  rw [← mul_assoc,hb,ha,hb,add_assoc]

abbrev Z (G : Type) [Group G] (k : ℕ) := upperCentralSeries G k

theorem conj_stable {F : G → ℝ} {k : ℕ} (hz : ∀ b ∈ Z G k, Stable F b)
    {a : G} (ha : Stable F a) {h : G} (hh : h ∈ Z G (k+1)) :
    Stable F (h⁻¹ * a * h) := by
  have hc : h⁻¹ * a * h * a⁻¹ ∈ Z G k := by
    simpa only [commutatorElement_def,inv_inv] using
      mem_upperCentralSeries_succ_iff.mp ((Z G _).inv_mem hh) a
  simpa using (hz _ hc).mul ha

theorem bounded_linear {a b C : ℝ} (h : ∀ j : ℕ, |(j : ℝ)*a + b| ≤ C) : a = 0 := by
  by_contra ha
  obtain ⟨j,hj⟩ := exists_nat_gt ((C+|b|)/|a|)
  have hl := (div_lt_iff₀ (abs_pos.mpr ha)).mp hj
  have hu := abs_sub ((j:ℝ)*a + b) b
  rw [add_sub_cancel_right,abs_mul,Nat.abs_cast] at hu
  linarith [h j]

theorem conj_value_aux {F B : G → ℝ} (hb : Bound F B) {k : ℕ}
    (hz : ∀ b ∈ Z G k, Stable F b) {h : G} (hh : h ∈ Z G (k+1))
    (l : ℕ) (a : G) (ha : Stable F a) (hl : a ∈ Z G l) :
    ∀ j : ℕ, F ((h^j)⁻¹ * a * h^j) = F a := by
  induction l generalizing a with
  | zero =>
    have he : a = 1 := Subgroup.mem_bot.mp hl
    simp [he]
  | succ l ih =>
    let c := h⁻¹ * a * h * a⁻¹
    have hc : c ∈ Z G k := by
      simpa only [commutatorElement_def,inv_inv] using
        mem_upperCentralSeries_succ_iff.mp ((Z G _).inv_mem hh) a
    have hlc : c ∈ Z G l := by
      simpa only [c,commutatorElement_def,inv_inv,mul_inv_rev,mul_assoc] using
        (Z G _).inv_mem (mem_upperCentralSeries_succ_iff.mp hl h⁻¹)
    have hst (j : ℕ) := conj_stable hz ha ((Z G _).pow_mem hh j)
    have he (j : ℕ) : F ((h^j)⁻¹ * a * h^j) = (j:ℝ)*F c + F a := by
      induction j with
      | zero => simp
      | succ j hj =>
        have hid : (h^(j+1))⁻¹ * a * h^(j+1) =
            ((h^j)⁻¹ * c * h^j) * ((h^j)⁻¹ * a * h^j) := by
          unfold c
          rw [pow_succ',mul_inv_rev]
          group
        rw [hid,hst j,ih c (hz c hc) hlc j,hj,Nat.cast_succ]
        ring
    have hzero : F c = 0 := by
      apply bounded_linear (b := F a) (C := B a)
      intro j
      have ht := hst j (h^j)
      rw [← mul_assoc,mul_inv_cancel_left,he] at ht
      have hi := hb a (h^j)
      rwa [ht,add_sub_cancel_left] at hi
    intro j
    rw [he,hzero,mul_zero,zero_add]

theorem shift_value [Group.IsNilpotent G] {F B : G → ℝ} (hb : Bound F B) {k : ℕ}
    (hz : ∀ b ∈ Z G k, Stable F b) {h : G} (hh : h ∈ Z G (k+1))
    {a : G} (ha : Stable F a) (x : G) :
    F (x * a * h) = F (x * h) + F a := by
  obtain ⟨l,hl⟩ := Group.IsNilpotent.nilpotent G
  have he := conj_value_aux hb hz hh l a ha (by simp [Z,hl]) 1
  rw [pow_one] at he
  have hs := conj_stable hz ha hh (x*h)
  rwa [he,← mul_assoc,← mul_assoc,mul_inv_cancel_right] at hs

end NilBohr.NilSystems.Components.Increments
