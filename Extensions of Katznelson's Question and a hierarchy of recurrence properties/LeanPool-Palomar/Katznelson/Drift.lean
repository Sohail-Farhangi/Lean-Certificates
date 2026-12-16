module
public import Katznelson.Defs

/-! Local drift estimates give approximate real heights. Use the
largest future profit after charging a cost per move. Paths of
length N have nonpositive profit, so no long-path duality is needed. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

def drift (d : ℕ → ℤ) (k : ℕ) := ∑ i ∈ range k, d i

@[simp] theorem drift_zero (d : ℕ → ℤ) : drift d 0 = 0 := by simp [drift]
theorem drift_succ (d : ℕ → ℤ) (k : ℕ) : drift d (k+1) = drift d k + d k :=
  sum_range_succ d k

def prepend {X : Type} (a : X) (f : ℕ → X) : ℕ → X
  | 0 => a
  | i+1 => f i

theorem drift_prepend (z : ℤ) (d : ℕ → ℤ) (k : ℕ) :
    drift (prepend z d) (k+1) = z + drift d k := by
  induction k with
  | zero => simp [drift,prepend]
  | succ k ih =>
    rw [drift_succ,ih,drift_succ,prepend,add_assoc]

variable {X : Type} {N : ℕ} {ν : ℝ} {J : X → X → ℤ → Prop}

def Travels (J : X → X → ℤ → Prop) (f : ℕ → X) (d : ℕ → ℤ) (k : ℕ) :=
  ∀ i < k, J (f i) (f (i+1)) (d i)

def Limited (J : X → X → ℤ → Prop) (N : ℕ) (ν : ℝ) :=
  ∀ f d, Travels J f d N → (drift d N:ℝ) ≤ ν * N

def profits (J : X → X → ℤ → Prop) (N : ℕ) (ν : ℝ) (x : X) : Set ℝ :=
  {v | ∃ k ≤ N, ∃ f d, f 0 = x ∧ Travels J f d k ∧ v = (drift d k:ℝ) - ν*k}

theorem zero_profit (x : X) : 0 ∈ profits J N ν x :=
  ⟨0,Nat.zero_le _,fun _ => x,fun _ => 0,rfl,by simp [Travels],by simp⟩

theorem drift_bound {d : ℕ → ℤ} {k : ℕ} (h : ∀ i < k, |d i| ≤ 1) :
    |drift d k| ≤ k := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := range k) (f := fun i => |d i|) (g := fun _ => (1:ℤ))
    (fun i hi => h i (mem_range.mp hi))

theorem bounded_profit (x : X) (hν : 0 < ν)
    (hb : ∀ x y e, J x y e → |e| ≤ 1) : BddAbove (profits J N ν x) := by
  refine ⟨N,?_⟩
  rintro _ ⟨k,hk,f,d,_,ht,rfl⟩
  have hl := (le_abs_self _).trans (drift_bound (fun i hi => hb _ _ _ (ht i hi)))
  apply (sub_le_self _ (show 0 ≤ ν * k by positivity)).trans
  exact_mod_cast (hl.trans (Int.ofNat_le.mpr hk))

theorem travel_prepend {x y : X} {z : ℤ} (h : J x y z)
    {f : ℕ → X} {d : ℕ → ℤ} {k : ℕ} (hf : f 0 = y) (ht : Travels J f d k) :
    Travels J (prepend x f) (prepend z d) (k+1) := by
  intro i hi
  cases i with
  | zero => simpa [prepend,hf] using h
  | succ i => exact ht i (by omega)

def potential (J : X → X → ℤ → Prop) (N : ℕ) (ν : ℝ) (x : X) :=
  -sSup (profits J N ν x)

theorem potential_lower (hN : 0 < N) (hν : 0 < ν)
    (hb : ∀ x y e, J x y e → |e| ≤ 1) (hlim : Limited J N ν)
    {x y : X} {z : ℤ} (h : J x y z) :
    (z:ℝ)-ν ≤ potential J N ν y - potential J N ν x := by
  let P := profits J N ν
  have hc {k : ℕ} (hk : k < N) {f : ℕ → X} {d : ℕ → ℤ}
      (hf : f 0 = y) (ht : Travels J f d k) :
      (drift d k:ℝ) - ν*k ≤ sSup (P x) - (z - ν) := by
    have hm : (drift (prepend z d) (k+1):ℝ) - ν*(k+1:ℕ) ∈ P x :=
      ⟨k+1,hk,_,_,rfl,travel_prepend h hf ht,rfl⟩
    have he := le_csSup (bounded_profit _ hν hb) hm
    rw [drift_prepend] at he
    push_cast at he
    change _ ≤ sSup (profits J N ν x) - _
    linarith
  have hs : sSup (P y) ≤ sSup (P x) - (z - ν) := by
    apply csSup_le ⟨0,zero_profit y⟩
    rintro _ ⟨k,hk,f,d,hf,ht,rfl⟩
    rcases eq_or_lt_of_le hk with hke|hke
    · subst k
      have he := hc hN (f := fun _ => y) (d := fun _ => 0) rfl (by simp [Travels])
      simp only [drift_zero,Int.cast_zero,Nat.cast_zero,mul_zero,sub_zero] at he
      exact (sub_nonpos.mpr (hlim _ _ ht)).trans he
    exact hc hke hf ht
  change _ ≤ -sSup (P y) - -sSup (P x)
  linarith

theorem heights (hN : 0 < N) (hν : 0 < ν) (hb : ∀ x y e, J x y e → |e| ≤ 1)
    (hs : ∀ x y e, J x y e → J y x (-e)) (hlim : Limited J N ν) :
    ∃ h : X → ℝ, ∀ x y e, J x y e → |h y - h x - (e:ℝ)| ≤ ν := by
  refine ⟨potential J N ν,fun x y e h => ?_⟩
  have hu := potential_lower hN hν hb hlim (hs x y e h)
  rw [Int.cast_neg] at hu
  rw [abs_le]
  constructor <;> linarith [potential_lower hN hν hb hlim h]

end Katznelson.FiniteRotation
end
