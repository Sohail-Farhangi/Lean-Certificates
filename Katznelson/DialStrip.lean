module
public import Katznelson.DialPi

/-! Pairwise disjoint strips of large primes give cyclic registers, disjoint orders, and coprimality against every positive integer up to a prescribed cutoff. -/
@[expose] public section
noncomputable section
namespace Katznelson.Dials
open Finset

variable {I J : Type} {U : ℕ} {p : I → ℕ} {q : J → ℕ}

structure Strip (p : I → ℕ) (U : ℕ) : Prop where
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p
  above : ∀ i, U < p i

def Fresh (G : Type) (U : ℕ) := ∀ n : ℕ, 0 < n → n ≤ U → (Nat.card G).Coprime n

theorem Strip.along (hp : Strip p U) (e : J → I) (hi : Function.Injective e) :
    Strip (fun j => p (e j)) U :=
  ⟨fun _ => hp.prime _,hp.inj.comp hi,fun _ => hp.above _⟩

variable [Fintype I] [Fintype J] [∀ i, NeZero (p i)] [∀ j, NeZero (q j)]

theorem register (p : I → ℕ) [∀ i, NeZero (p i)] :
    Nat.card (∀ i, ZMod (p i)) = ∏ i, p i := by
  simp only [Nat.card_pi,Nat.card_eq_fintype_card,ZMod.card]

theorem Strip.fresh (hp : Strip p U) : Fresh (∀ i, ZMod (p i)) U := by
  intro n hn h
  rw [register]
  exact Nat.Coprime.prod_left fun i _ => (hp.prime i).coprime_iff_not_dvd.mpr
    (fun he => (hp.above i).not_ge ((Nat.le_of_dvd hn he).trans h))

theorem Strip.separate (hp : Strip p U) (hq : Strip q U) (h : ∀ i j, p i ≠ q j) :
    Nat.Coprime (Nat.card (∀ i, ZMod (p i))) (Nat.card (∀ j, ZMod (q j))) := by
  rw [register,register]
  exact Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun j _ =>
    (Nat.coprime_primes (hp.prime i) (hq.prime j)).mpr (h i j)

theorem Strip.cyclic (hp : Strip p U) : IsAddCyclic (∀ i, ZMod (p i)) :=
  prime_cycles hp.inj hp.prime

theorem Fresh.prod {G H : Type} (h : Fresh G U) (g : Fresh H U) : Fresh (G × H) U := by
  intro n hn h'
  rw [Nat.card_prod]
  exact (h n hn h').mul_left (g n hn h')

theorem Fresh.pi {G : I → Type} (h : ∀ i, Fresh (G i) U) : Fresh (∀ i, G i) U := by
  intro n hn h'
  rw [Nat.card_pi]
  exact Nat.Coprime.prod_left fun i _ => h i n hn h'

end Katznelson.Dials
end
