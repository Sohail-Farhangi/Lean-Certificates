module
public import Katznelson.BiasFree
public import Katznelson.Primes

/-! Explicit polynomial-in-the-walk-count primes, with N^6 independent samples and moment index 64L. This replaces the concentration and prime-number estimates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {N L p t : ℕ}

theorem base_power (hN : 6 ≤ N) (e : ℕ) (he : 0 < e) : N ≤ N^e :=
  le_self_pow₀ (by omega) he.ne'

theorem relation_size (hN : 6 ≤ N) (hL : 0 < L) (hp : N^(20*L) < p) :
    2*(2*N^6+1)^(2*L) < p := by
  have hs : 2*N^6+1 ≤ N^7 := by
    have he : 1 ≤ N^6 := by have := base_power hN 6 (by decide); omega
    rw [show 7=6+1 by decide,pow_succ N 6]
    nlinarith
  apply lt_of_le_of_lt _ hp
  calc
    _ ≤ N * (N^7)^(2*L) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hs _)
    _ = N^(1+7*(2*L)) := by rw [pow_add,pow_one,pow_mul N 7]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem sample_size {g : ℕ} (hN : 6 ≤ N) (hL : 0 < L) (hp : p ≤ N^(60*L))
    (hg : g ≤ N) (ht : t*(64*L) ≤ N^2) :
    2*(p*g*(t*(64*L))^(2*(64*L))) < (N^6)^(64*L) := by
  calc
    _ ≤ N * (N^(60*L)*N*(N^2)^(2*(64*L))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hp hg)
        (Nat.pow_le_pow_left ht _))
    _ = N^(1+(60*L+1+2*(2*(64*L)))) := by
      rw [pow_add,pow_one,pow_add,pow_add,pow_one,pow_mul N 2]
    _ < N^(6*(64*L)) := by
      exact pow_lt_pow_right₀ (by omega) (by omega)
    _ = _ := pow_mul _ _ _

theorem choices_large {J : Type} [Fintype J] (hN : 6 ≤ N) (hL : 0 < L)
    (hj : Fintype.card J ≤ N^2) :
    ∃ p : J → ℕ, Function.Injective p ∧ ∀ j, (p j).Prime ∧ N^(20*L) < p j ∧ p j ≤ N^(60*L) := by
  have ht := base_power hN (10*L) (by omega)
  obtain ⟨f,hi,h⟩ := FiniteRotation.fresh_primes (hN.trans ht)
    (hj.trans (Nat.pow_le_pow_left ht 2))
  refine ⟨f,hi,fun j => ?_⟩
  simpa only [← pow_mul,show 10*L*2=20*L by ring,show 10*L*6=60*L by ring] using h j

theorem generators {G : Type} [AddCommGroup G] [Fintype G] [Fact p.Prime] (hN : 6 ≤ N) (hL : 0 < L)
    (hp : N^(20*L) < p) (hp' : p ≤ N^(60*L)) (hg : Fintype.card G ≤ N)
    (ht : 0 < t) (ht' : t*(64*L) ≤ N^2) :
    ∃ a : Samples (Fin (N^6)) p G, Free (fst a) (2*L) ∧ Bias a (1/(t:ℝ)) := by
  have hM : 0 < N^6 := by positivity
  have : Nonempty (Fin (N^6)) := ⟨⟨0,hM⟩⟩
  have hl : 2*L < p := lt_trans
    ((show 2*L ≤ 20*L by omega).trans_lt (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (show 2 ≤ N by omega) _))) hp
  apply fresh _ (64*L) t ht hl
  · rw [Fintype.card_fin]; exact relation_size hN hL hp
  rw [Fintype.card_prod,ZMod.card,Fintype.card_fin]
  exact sample_size hN hL hp' hg ht'

end Katznelson.Channels
end
