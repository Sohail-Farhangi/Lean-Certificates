module
public import Katznelson.SwitchRegister

/-! The preceding-band compensators in a phase are exactly fixed on a step at that band or any later band. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {p q : Fin B → ℕ} {U X : Type}
    {k : Ringlets q} {a : Tokens p q U} {b j : Fin B} {i : U} {v : Masks p q}

abbrev Charges (X : Type) (p : Fin B → ℕ) := ∀ b, Fin B → X → ZMod (p b) → ℝ

def penalty (h : Charges X p) (x : X) (y : Ringlets p) (j : Fin B) : ℝ :=
  ∑ b ∈ Iio j, h b j x (y b)

def phase (h : Charges X p) (x : X) (v : Masks p q) (j : Fin B) : Torus :=
  turn (v.2 j) - ((penalty h x v.1 j):Torus)

theorem penalty_same (h : Charges X p) (x : X) (v : Masks p q)
    (k : Ringlets q) (a : Tokens p q U) (i : U) (hj : j ≤ b) :
    penalty h x (v + hop k a b i).1 j = penalty h x v.1 j := by
  apply sum_congr rfl
  intro l hl
  rw [keeps k a v i ((mem_Iio.mp hl).trans_le hj).ne]

theorem penalty_add (h : Charges X p) (x : X) (v : Masks p q)
    (k : Ringlets q) (a : Tokens p q U) (i : U) (hj : b < j) :
    penalty h x (v + hop k a b i).1 j - penalty h x v.1 j =
      h b j x (v.1 b + (a b i).1) - h b j x (v.1 b) := by
  rw [penalty,penalty,← sum_sub_distrib,sum_eq_single_of_mem b (mem_Iio.mpr hj),pushes]
  intro l _ hl
  rw [keeps k a v i hl,sub_self]

theorem earlier (h : Charges X p) (x : X) (v : Masks p q)
    (k : Ringlets q) (a : Tokens p q U) (i : U) (hj : j < b) :
    phase h x (v + hop k a b i) j = phase h x v j := by
  rw [phase,phase,penalty_same h x v k a i hj.le,same_reg k a v i hj]

theorem own [∀ l, NeZero (q l)] (h : Charges X p) (x : X) (v : Masks p q)
    (k : Ringlets q) (a : Tokens p q U) (b : Fin B) (i : U) (m : ℕ) :
    dist (rot (phase h x (v + hop k a b i) b)) (twist m 1 * rot (phase h x v b)) =
      dist (rot (turn (k b))) (twist m 1) := by
  have he : phase h x (v + hop k a b i) b = turn (k b) + phase h x v b := by
    rw [phase,phase,penalty_same h x v k a i le_rfl,own_reg,turn_add]
    abel
  rw [he,rot_add,spin_right]

end Katznelson.Switches
end
