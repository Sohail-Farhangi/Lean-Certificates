module

public import PMix.Transvections
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Sort

/-!
# The two families of labelled loop products at reversal (§4.1)

Here we evaluate the products in the specified winner/loser lists. A run
with fixed winner and distinct losers can be evaluated in any order. For
Dᵢ the three lists of losers are 0,...,i−1, then n,...,i+1, then i,...,n−1,
where n is the last of the n+1 letters. Their products are taken in reading
order. These calculations do not require even dimension.
-/

@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix

namespace PMix.Reversal

variable (R : Type*) [CommRing R] {d n : ℕ}

/-- The contribution of a whole run with one winner, minus the identity. -/
def block (w : Fin d) (S : Finset (Fin d)) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦ if w = i ∧ j ∈ S then 1 else 0

theorem block_mul (w u : Fin d) (S T : Finset (Fin d)) :
    block R w S * block R u T = if u ∈ S then block R w T else 0 := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_single u]
  · by_cases h : u ∈ S <;> by_cases hi : w = i <;>
      simp [h, block, hi]
  · intro k _ hk
    simp [block, Ne.symm hk]
  · simp

theorem block_disjoint_add (w : Fin d) {S T : Finset (Fin d)} (h : Disjoint S T) :
    block R w S + block R w T = block R w (S ∪ T) := by
  ext i j
  by_cases hs : j ∈ S
  · simp [block, hs, disjoint_left.mp h hs]
  · simp [block, hs]

@[simp] theorem block_empty (w : Fin d) : block R w ∅ = 0 := by
  ext
  simp [block]

@[simp] theorem block_singleton (w j : Fin d) :
    block R w {j} = Matrix.single w j 1 := by
  ext i k
  simp [block, Matrix.single_apply, eq_comm]

def run (w : Fin d) (losers : List (Fin d)) : Matrix (Fin d) (Fin d) R :=
  (losers.map fun j ↦ Matrix.transvection w j 1).prod

theorem run_eq (w : Fin d) (l : List (Fin d)) (hl : l.Nodup) (hw : w ∉ l) :
    run R w l = 1 + block R w l.toFinset := by
  induction l with
  | nil => simp [run]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    have hw' : w ≠ j ∧ w ∉ l := by simpa using hw
    have hh : Disjoint ({j} : Finset (Fin d)) l.toFinset := by simp [hj]
    change Matrix.transvection w j 1 * run R w l = _
    rw [ih hl hw'.2, transvection, ← block_singleton, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, block_mul, ite_eq_right (by simpa using hw'.1),
      add_zero, add_assoc, add_comm (block R w l.toFinset), block_disjoint_add R w hh]
    simp

/-- Top run up to but not including loser i. -/
def topStart (i : Fin (n+1)) :=
  run R (Fin.last n) ((Iio i).sort (· ≤ ·))

/-- Full bottom tour when i is the bottom winner. -/
def bottomSweep (i : Fin (n+1)) :=
  run R i ((Ioi i).sort (· ≥ ·))

/-- Remaining top run, starting at loser i. -/
def topEnd (i : Fin (n+1)) :=
  run R (Fin.last n) ((Ico i (Fin.last n)).sort (· ≤ ·))

/-- D, the product of a complete top tour. -/
def topLoop (n : ℕ) := topStart R (Fin.last n)

/-- Dᵢ; for i = n the bottom tour is empty. -/
def detour (i : Fin (n+1)) := topStart R i * bottomSweep R i * topEnd R i

theorem topStart_eq (i : Fin (n+1)) :
    topStart R i = 1 + block R (Fin.last n) (Iio i) := by
  unfold topStart
  rw [run_eq _ _ _ (sort_nodup _ _) (by simp [not_lt.mpr (Fin.le_last i)]), sort_toFinset]

theorem bottomSweep_eq (i : Fin (n+1)) :
    bottomSweep R i = 1 + block R i (Ioi i) := by
  unfold bottomSweep
  rw [run_eq _ _ _ (sort_nodup _ _) (by simp), sort_toFinset]

theorem topEnd_eq (i : Fin (n+1)) :
    topEnd R i = 1 + block R (Fin.last n) (Ico i (Fin.last n)) := by
  unfold topEnd
  rw [run_eq _ _ _ (sort_nodup _ _) (by simp), sort_toFinset]

theorem generator_blocks (i : Fin d) :
    generator R i = block R i (Ioi i) - block R i (Iio i) := by
  ext j k
  by_cases h : j = i
  · subst j
    rcases lt_trichotomy i k with hh|hh|hh
    · simp [generator, form_above R hh, block, hh, hh.not_gt]
    · simp [generator, block, hh]
    · simp [generator, form_below R hh, block, hh, hh.not_gt]
  · simp [generator, block, h, Ne.symm h]

theorem topLoop_eq (n : ℕ) : topLoop R n = shear R (Fin.last n) (-1) := by
  have h : Ioi (Fin.last n) = ∅ :=
    eq_empty_of_forall_notMem fun j hj ↦ (Fin.le_last j).not_gt (mem_Ioi.mp hj)
  simp [topLoop, topStart_eq, shear, generator_blocks, h]

theorem top_split (i : Fin (n+1)) : topStart R i * topEnd R i = topLoop R n := by
  have hu : Iio i ∪ Ico i (Fin.last n) = Iio (Fin.last n) := by
    ext j
    simp only [mem_union, mem_Iio, mem_Ico]
    exact ⟨fun h ↦ h.elim (fun h' ↦ h'.trans_le (Fin.le_last i)) And.right,
      fun h ↦ (lt_or_ge j i).imp_right fun hi ↦ ⟨hi,h⟩⟩
  have hd : Disjoint (Iio i) (Ico i (Fin.last n)) :=
    disjoint_left.mpr fun j hj hk ↦ (mem_Iio.mp hj).not_ge (mem_Ico.mp hk).1
  rw [topLoop, topStart_eq, topStart_eq, topEnd_eq, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one, block_mul,
    ite_eq_right (by simp [not_lt.mpr (Fin.le_last i)]), add_zero, add_assoc,
    add_comm (block R (Fin.last n) (Ico i (Fin.last n))), block_disjoint_add R _ hd, hu]

theorem bottom_conjugation {i : Fin (n+1)} (hi : i < Fin.last n) :
    topStart R i * bottomSweep R i = shear R i 1 * topStart R i := by
  rw [topStart_eq, bottomSweep_eq, shear, one_smul, generator_blocks]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    block_mul, mem_Iio, mem_Ioi, lt_irrefl, ite_false, ite_eq_left hi, ite_eq_right hi.not_gt,
    add_zero, sub_zero]
  abel

theorem detour_eq {i : Fin (n+1)} (hi : i < Fin.last n) :
    detour R i = shear R i 1 * topLoop R n := by
  rw [detour, bottom_conjugation R hi, Matrix.mul_assoc, top_split]

/-- The loop ratio giving the other elementary symplectic shears. -/
theorem detour_ratio {i : Fin (n+1)} (hi : i < Fin.last n) :
    detour R i * (topLoop R n)⁻¹ = 1 + generator R i := by
  rw [detour_eq R hi, topLoop_eq, Matrix.mul_assoc, shear_inv, shear_add, add_neg_cancel,
    shear_zero, Matrix.mul_one, shear, one_smul]

theorem topLoop_symplectic (n : ℕ) :
    (topLoop R n)ᵀ * form R (n+1) * topLoop R n = form R (n+1) := by
  rw [topLoop_eq, shear_symplectic]

theorem symplectic_mul {A B : Matrix (Fin d) (Fin d) R}
    (ha : Aᵀ * form R d * A = form R d) (hb : Bᵀ * form R d * B = form R d) :
    (A * B)ᵀ * form R d * (A * B) = form R d := by
  rw [transpose_mul, ← Matrix.mul_assoc _ A B, Matrix.mul_assoc _ _ (form R d),
    Matrix.mul_assoc _ _ A, ha, hb]

theorem detour_symplectic {i : Fin (n+1)} (hi : i < Fin.last n) :
    (detour R i)ᵀ * form R (n+1) * detour R i = form R (n+1) := by
  rw [detour_eq R hi]
  exact symplectic_mul R (shear_symplectic R i 1) (topLoop_symplectic R n)

end PMix.Reversal
