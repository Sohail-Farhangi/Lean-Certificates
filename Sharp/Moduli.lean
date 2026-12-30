module

public import Sharp.Cube
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Dist

/-! # An exact Chinese remainder embedding of the Hamming cube -/

@[expose] public section

noncomputable section
open Finset

namespace Sharp

open scoped Function

structure Moduli (n : ℕ) where
  q : Fin n → ℕ
  prime : ∀ i, Nat.Prime (q i)
  big : ∀ i, 2 < q i
  inj : Function.Injective q

variable {n : ℕ}

theorem moduli_large (n N : ℕ) : ∃ m : Moduli n, ∀ i, N ≤ m.q i := by
  have h (k : ℕ) : ∃ p > k, 2 < p ∧ N ≤ p ∧ Nat.Prime p := by
    obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (k+N+3)
    exact ⟨p,by omega,by omega,by omega,hp'⟩
  obtain ⟨f,hf,hf'⟩ := Nat.exists_strictMono_subsequence h
  exact ⟨⟨fun i => f i,fun i => (hf' i).2.2,fun i => (hf' i).1,
    hf.injective.comp Fin.val_injective⟩,fun i => (hf' i).2.1⟩

namespace Moduli

variable (m : Moduli n)

def Q := ∏ i, m.q i

theorem cop : (↑(univ : Finset (Fin n)) : Set (Fin n)).Pairwise (Nat.Coprime on m.q) :=
  fun i _ j _ hij => (Nat.coprime_primes (m.prime i) (m.prime j)).mpr (m.inj.ne hij)

theorem nz (i : Fin n) (_ : i ∈ (univ : Finset _)) : m.q i ≠ 0 :=
  (m.prime i).ne_zero

def φ (x : Cube n) : ℕ :=
  Nat.chineseRemainderOfFinset (fun i => (x i).val) m.q univ m.nz m.cop

theorem φ_lt (x : Cube n) : m.φ x < m.Q :=
  Nat.chineseRemainderOfFinset_lt_prod _ _ m.nz m.cop

theorem φ_mod (x : Cube n) (i : Fin n) : m.φ x ≡ (x i).val [MOD m.q i] :=
  (Nat.chineseRemainderOfFinset (fun i => (x i).val) m.q univ m.nz m.cop).2 i (mem_univ i)

theorem φ_equal (x y : Cube n) (i : Fin n) :
    m.φ x ≡ m.φ y [MOD m.q i] ↔ x i = y i := by
  constructor
  · intro he
    exact ZMod.val_injective 2 (((m.φ_mod x i).symm.trans (he.trans (m.φ_mod y i))).eq_of_lt_of_lt
      ((x i).val_lt.trans (m.big i)) ((y i).val_lt.trans (m.big i)))
  · intro he
    exact (m.φ_mod x i).trans (he.symm ▸ (m.φ_mod y i).symm)

theorem φ_inj : Function.Injective m.φ :=
  fun x y he => funext fun i => (m.φ_equal x y i).mp (by rw [he])

end Moduli


def smallRes (q : ℕ) (r : ℤ) := r ≡ 0 [ZMOD q] ∨ r ≡ 1 [ZMOD q] ∨ r ≡ -1 [ZMOD q]

namespace Moduli

variable (m : Moduli n)

def diff (x y : Cube n) := (m.φ x:ℤ) - m.φ y

theorem diff_res (x y : Cube n) (i : Fin n) : smallRes (m.q i) (m.diff x y) := by
  have h := (Int.natCast_modEq_iff.mpr (m.φ_mod x i)).sub
    (Int.natCast_modEq_iff.mpr (m.φ_mod y i))
  unfold smallRes diff
  rcases cases_bit (x i) with a|a <;> rcases cases_bit (y i) with b|b <;>
    simp [a,b] at h <;> tauto

theorem diff_zero (x y : Cube n) (i : Fin n) :
    m.diff x y ≡ 0 [ZMOD m.q i] ↔ x i = y i := by
  rw [← m.φ_equal, ← Int.natCast_modEq_iff, diff, Int.modEq_zero_iff_dvd]
  exact (Int.modEq_iff_dvd (a := (m.φ y:ℤ)) (b := m.φ x)).symm.trans ⟨Int.ModEq.symm,Int.ModEq.symm⟩

def D (d : ℕ) : Set ℕ :=
  {r | 0 < r ∧ r < m.Q ∧ (∀ i, smallRes (m.q i) r) ∧
    #{i | ¬(r:ℤ) ≡ 0 [ZMOD m.q i]} = d}

theorem diff_mem {x y : Cube n} (h : m.φ y < m.φ x) :
    m.φ x - m.φ y ∈ m.D (distH x y) := by
  have h' : ((m.φ x - m.φ y:ℕ) : ℤ) = m.diff x y := Nat.cast_sub h.le
  refine ⟨by omega,(Nat.sub_le _ _).trans_lt (m.φ_lt _),?_,?_⟩
  · intro i; rw [h']; exact m.diff_res x y i
  · rw [distH_eq]
    simp only [h',m.diff_zero]

theorem edge {x y : Cube n} {d : ℕ} (hd : 0 < d) (h : distH x y = d) :
    Nat.dist (m.φ x) (m.φ y) ∈ m.D d := by
  rcases lt_trichotomy (m.φ x) (m.φ y) with h'|h'|h'
  · have he : distH y x = d := by rw [← h,distH,distH,add_comm]
    rw [Nat.dist_eq_sub_of_le h'.le,← he]
    exact m.diff_mem h'
  · have := m.φ_inj h'
    simp [distH,this,wt_eq_zero.mpr rfl] at h
    omega
  · rw [Nat.dist_eq_sub_of_le_right h'.le,← h]
    exact m.diff_mem h'

end Moduli

end Sharp
