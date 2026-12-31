module

public import PMix.Tours
public import Mathlib.Basic.Real.Basic

/-! # Repeated detours at reversal -/
@[expose] public section
open Matrix
namespace PMix.Reversal
open PMix.Rauzy
variable {n : ℕ}

def weave (i : Fin (n+1)) (m : ℕ) :=
  arrows .top (Fin.last n) (before i) ++ copies (arrows .bottom i (descending i)) m ++
  arrows .top (Fin.last n) (after i)

theorem walk_weave {i : Fin (n+1)} (hi : i < Fin.last n) (m : ℕ) :
    Walk (reversal n) (weave i m) (reversal n) :=
  ((walk_topStart i).append ((walk_bottomSweep hi).copies m)).append (walk_topEnd i)

theorem product_weave (R : Type*) [CommRing R] {i : Fin (n+1)} (hi : i < Fin.last n) (m : ℕ) :
    product R (weave i m) = shear R i m * topLoop R n := by
  have hh : topStart R i * bottomSweep R i ^ m = (shear R i 1) ^ m * topStart R i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,bottom_conjugation R hi,
        Matrix.mul_assoc]
  rw [weave,product_append,product_append,product_copies,product_arrows,product_arrows,
    product_arrows]
  change topStart R i * bottomSweep R i ^ m * topEnd R i = _
  rw [hh,shear_pow,mul_one,Matrix.mul_assoc,top_split]

theorem loop_ray (i : Fin (n+1)) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ m : ℕ, ∃ E, Walk (reversal n) E (reversal n) ∧
      product ℝ E = shear ℝ i (m * s) * topLoop ℝ n := by
  rcases (Fin.le_last i).eq_or_lt with h|h
  · subst i
    refine ⟨-1,neg_ne_zero.mpr one_ne_zero,fun m ↦
      ⟨_,(walk_topLoop n).copies (m+1),?_⟩⟩
    rw [product_copies,product_topWord,pow_succ,topLoop_eq,shear_pow]
  · refine ⟨1,one_ne_zero,fun m ↦ ⟨_,walk_weave h m,?_⟩⟩
    rw [product_weave ℝ h,mul_one]

end PMix.Reversal
