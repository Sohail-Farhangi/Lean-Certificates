module

public import PCoeff.LineForm
public import PCoeff.MosaicClassify

/-! # Identical height functions give one class and a small common jump -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Twins
open PMix.Fixed.Order PMix.Fixed.Mosaic


def Pair (p : Rows (Fin k)) (i j : Fin k) :=
  i ≠ j ∧ ∀ y, height p y i = height p y j

theorem Pair.together (h : Pair p i j) (hp : p.Valid) :
    height p (atom j - atom i) = 0 := by
  apply height_zero hp
  intro y
  rw [dotProduct_sub,dot_atom,dot_atom,h.2,sub_self]

theorem diag (hp : p.Valid) (i : Fin k) : form p i i = 0 := by
  have hh := congrFun (congrFun (skew hp) i) i
  rw [transpose_apply,neg_apply] at hh
  linarith

theorem Pair.silent (h : Pair p i j) (hp : p.Valid) :
    form p j i = 0 := by
  rw [basis_form,h.2,← basis_form,diag hp]

def coefficient (p : Rows (Fin k)) := 1 + k * Pencil.formBound p

theorem coefficient_one (p : Rows (Fin k)) : 1 ≤ coefficient p :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Pencil.formBound_nn p))

theorem Pair.jump (h : Pair p i j) (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hd : 0 ≤ d) (hs : ∀ a, a ≠ i → a ≠ j → x a ≤ d) :
    |p.jump x i| ≤ coefficient p * d := by
  have eq : |p.jump x i| = |(x ᵥ* form p) i| := by rw [applied,height_jump,Pi.neg_apply,abs_neg]
  rw [eq,vecMul,dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh : ∀ a, |x a * form p a i| ≤ Pencil.formBound p * d := by
    intro a
    have hz := mul_nonneg (Pencil.formBound_nn p) hd
    by_cases hi : a = i
    · simpa only [hi,diag hp,mul_zero,abs_zero] using hz
    by_cases hj : a = j
    · simpa only [hj,h.silent hp,mul_zero,abs_zero] using hz
    rw [abs_mul,abs_of_pos (hx a),mul_comm]
    exact mul_le_mul (Pencil.form_le _ _ _) (hs _ hi hj) (hx a).le (Pencil.formBound_nn p)
  refine (Finset.sum_le_sum (s:=Finset.univ) fun a _ ↦ hh a).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,coefficient]
  linarith

end Twins

end Traverse
end PMix.Fixed
