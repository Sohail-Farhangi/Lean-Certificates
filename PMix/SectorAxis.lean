module

public import PMix.SectorTransport
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Commutation on the set of components -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
variable {X Γ : Type*} {g : Γ → X → X} {d : ℕ}

variable {L : Type*} [Field L]

structure Axis (L : Type*) [AddZeroClass L] (g : Γ → X → X) where
  shift : L → Equiv.Perm X
  zero : ∀ x, shift 0 x = x
  add : ∀ a b x, shift (a + b) x = shift b (shift a x)
  act : ∀ a, Acts g (shift a)

def Commutes (g : Γ → X → X) (d : ℕ) (u v : Equiv.Perm X) :=
  ∀ x, v (u x) ∈ cluster (patches g d) (u (v x))

variable {u v w : Equiv.Perm X}

theorem Commutes.swap (h : Commutes g d u v) : Commutes g d v u := fun x ↦ back (h x)

theorem Commutes.append (h : Commutes g d u v) (k : Commutes g d w v)
    (ha : Acts g w) (hm : Moves g) :
    Commutes g d (u.trans w) v := fun x ↦ chain (ha.push hm (h x)) (k (u x))

theorem Axis.mul_commutes (A : Axis L g) {a : L} (hm : Moves g)
    (hc : Commutes g d (A.shift a) v) (n : ℕ) :
    Commutes g d (A.shift (n * a)) v := by
  induction n with
  | zero =>
    intro x
    simp only [Nat.cast_zero,zero_mul,A.zero]
    exact root_mem _ _
  | succ n ih =>
    intro x
    rw [Nat.cast_succ,add_mul,one_mul,A.add,A.add]
    exact ih.append hc (A.act _) hm x

theorem Axis.all_commute [LinearOrder L] [IsStrictOrderedRing L] [Archimedean L] (A : Axis L g) {ε : L} (he : 0 < ε) (hm : Moves g)
    (hc : ∀ a, |a| < ε → Commutes g d (A.shift a) v) (b : L) :
    Commutes g d (A.shift b) v := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|b| / ε)
  have hp : 0 < (n : L) := lt_of_le_of_lt (div_nonneg (abs_nonneg _) he.le) hn
  have hb : |b / n| < ε := by
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ he).mp hn
  simpa only [mul_div_cancel₀ _ hp.ne'] using A.mul_commutes hm (hc _ hb) n

end PMix.Sectors
