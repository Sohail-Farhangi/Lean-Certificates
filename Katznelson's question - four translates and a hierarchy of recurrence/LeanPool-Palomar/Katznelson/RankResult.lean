module
public import Katznelson.HorizontalValues
public import Katznelson.LocalSpectrum

/-! Avoiding a prescribed finite set of primes, and expressing all three probabilities as exact fractions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Switches Palette Spin
open scoped Real


open Finset

open Classical in
def fraction {X : Type} [Fintype X] (P : X → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / Fintype.card X

theorem fraction_lt {X : Type} [Fintype X] [Nonempty X] {P : X → Prop} {ξ : ℝ}
    (h : Less ξ P) : fraction P < ξ := by
  classical
  unfold fraction
  rw [div_lt_iff₀ (by positivity)]
  exact h _ (fun _ ht => (mem_filter.mp ht).2)

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

theorem mask_coprime (C : Kit B w β K U δ) (i : I) :
    (Nat.card C.X).Coprime (Nat.card (C.Y i)) := by
  have h := C.relative
  rw [Kit.MasksAt,Nat.card_pi] at h
  exact Nat.coprime_prod_right_iff.mp h i (mem_univ _)

theorem avoids_primes (C : Kit B w β K U δ) (p : ℕ) (hp : p.Prime) (hle : p ≤ U) :
    ¬ p ∣ Nat.card C.X ∧ ∀ i, ¬ p ∣ Nat.card (C.Y i) := by
  have h := (C.fresh p hp.pos hle).symm
  rw [Nat.card_prod,Nat.card_pi,Nat.coprime_mul_iff_right,Nat.coprime_prod_right_iff] at h
  exact ⟨hp.coprime_iff_not_dvd.mp h.1,fun i => hp.coprime_iff_not_dvd.mp (h.2 i (mem_univ _))⟩

/-- Lemma C.1: all choices at a rank are simultaneous. In particular the
two conditional bounds apply to *the same* channels as the graph. -/
theorem local_rank [Nonempty I] [DecidableEq I]
    (B : I → ℕ) (w : ∀ i, Fin (B i) → ℕ) (β : I → ℝ) (K : ℕ) {δ ξ : ℝ}
    (hb : ∀ i, 0 < B i) (hβ : ∀ i, 0 < β i)
    (hK : 2 ≤ K) (hd : 0 < δ) (hx : 0 < ξ) (F : Finset ℕ) :
    ∃ U, ∃ C : Kit B w β K U δ,
      (∀ p ∈ F, Nat.Prime p → ¬ p ∣ Nat.card C.X ∧ ∀ i, ¬ p ∣ Nat.card (C.Y i)) ∧
      (∀ i, (Nat.card C.X).Coprime (Nat.card (C.Y i))) ∧
      (∀ x, fraction (C.rare x) < ξ) ∧ (∀ y, fraction (fun x => C.rare x y) < ξ) ∧
      fraction (fun v : C.X × C.MasksAt => C.bad v.1 v.2 = true) < ξ := by
  obtain ⟨U,hu,C,h₁,h₂,h₃⟩ := Switches.simultaneous B w β K (F.sup id) hb hβ hK hd hx
  exact ⟨U,C,fun p hp h => avoids_primes C p h ((le_sup (f := id) hp).trans hu),
    mask_coprime C,fun x => fraction_lt (h₁ x),fun y => fraction_lt (h₂ y),fraction_lt h₃⟩

end Katznelson.Paper
end
