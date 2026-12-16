module
public import Katznelson.RouteFrame

/-! The low component is independent of the diagram size. It changes by one modulo five for either type. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

def broad (i : ℕ) := 1000*q i
def spacing (i : ℕ) (a : Bool) : ℕ := 100 * (if a then broad i else 1)
def base (i : ℕ) (a : Bool) (b : ZMod (q i)) : ℤ :=
  (spacing i a:ℤ)*b.val
def shift (i : ℕ) (a : Bool) (b c : ZMod (q i)) : ℤ :=
  1 + (base i a c - base i a b)

def V (i : ℕ) := 100000 * (broad i * q i)

theorem margin (i : ℕ) : 10 ≤ (broad i:ℤ) ∧ 1000*(broad i:ℤ) ≤ V i := by
  have h := lower i
  have h' := Nat.le_mul_of_pos_right (broad i) (by omega : 0 < q i)
  unfold V
  constructor
  · unfold broad; omega
  omega

theorem v_large (i : ℕ) : q i ≤ V i := by
  have h := (margin i).2
  unfold broad at h
  omega

theorem v_pos (i : ℕ) : 0 < V i := (NeZero.pos _).trans_le (v_large i)

theorem phase (i : ℕ) (a : Bool) (b c : ZMod (q i)) :
    (shift i a b c : ZMod 5) = 1 := by
  have h : (100 : ZMod 5) = 0 := by decide
  simp [shift,base,spacing,h]

theorem distance {i : ℕ} (a : Bool) {b c : ZMod (q i)} (h : b.val ≠ c.val) :
    (spacing i a:ℤ)-1 ≤ |shift i a b c| ∧
    |shift i a b c| ≤ (spacing i a:ℤ)*q i + 1 := by
  have hq := b.val_lt
  have hr := c.val_lt
  have hh : (1:ℤ) ≤ |(c.val:ℤ)-b.val| := by rw [abs_eq_max_neg]; omega
  have hd : |(c.val:ℤ)-b.val| ≤ q i := by rw [abs_eq_max_neg]; omega
  have hs : (0:ℤ) ≤ spacing i a := by positivity
  have hu : (spacing i a:ℤ) ≤ |base i a c-base i a b| ∧
      |base i a c-base i a b| ≤ (spacing i a:ℤ)*q i := by
    rw [base,base,← mul_sub,abs_mul,abs_of_nonneg hs]
    exact ⟨le_mul_of_one_le_right hs hh,mul_le_mul_of_nonneg_left hd hs⟩
  unfold shift
  simp only [abs_eq_max_neg] at hu ⊢
  omega

theorem safe {i : ℕ} (a : Bool) {b c : ZMod (q i)} (h : b.val ≠ c.val) :
    100*(|shift i a b c|+1) < (V i : ℤ) ∧
    (if a then 20*(broad i:ℤ)+1 < |shift i a b c|
      else 20*1+1 < |shift i a b c| ∧ |shift i a b c|+1 ≤ broad i) := by
  have hd := distance a h
  have hm := margin i
  have hb : (broad i:ℤ) = 1000*(q i:ℤ) := by simp [broad]
  have hx := lower i
  have hv : (V i:ℤ) = 100000 * ((broad i:ℤ) * q i) := by simp [V]
  have hw : (0:ℤ) < (broad i:ℤ) * q i := by
    have : 0 < broad i := by omega
    have : 0 < q i := by omega
    positivity
  cases a <;> simp only [spacing,Bool.false_eq_true,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat,
    mul_one,mul_assoc] at hd ⊢ <;> omega

end Katznelson.Routing
end
