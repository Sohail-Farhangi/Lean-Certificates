module
public import Katznelson.BiasLength
public import Mathlib.Algebra.Field.ZMod

/-! Sparse displacements and their projection onto the prime cyclic group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I F G : Type} [Fintype I] [AddCommGroup F] [AddCommGroup G]

def span (v : I → ℤ) (a : I → F) := ∑ i, v i • a i

theorem span_add (v w : I → ℤ) (a : I → F) :
    span (v+w) a = span v a + span w a := by
  simp only [span,Pi.add_apply,add_smul,sum_add_distrib]

theorem span_sub (v w : I → ℤ) (a : I → F) :
    span (v-w) a = span v a - span w a := by
  simp only [span,Pi.sub_apply,sub_smul,sum_sub_distrib]

theorem span_single [DecidableEq I] (i : I) (z : ℤ) (a : I → F) :
    span (Pi.single i z) a = z • a i := by
  unfold span
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  simp [Pi.single_eq_of_ne hj]

def Free (a : I → F) (L : ℕ) := ∀ v, length v ≤ L → span v a = 0 → v = 0

theorem span_shift [DecidableEq I] (v : I → ℤ) (a : I → F × G) (i : I) (c : F) :
    span v (fun j => ((a + Pi.single i (c,0) : I → F × G) j).1) =
      span v (fun j => (a j).1) + v i • c := by
  simp only [span,Pi.add_apply,Prod.fst_add,smul_add,sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  simp [Pi.single_eq_of_ne hj]

variable {p : ℕ} [Fact p.Prime] [DecidableEq I] [Fintype G]

omit [DecidableEq I] in
theorem short_cast {v : I → ℤ} {i : I} (hv : v i ≠ 0) (hs : length v < p) :
    (v i : ZMod p) ≠ 0 := by
  intro e
  have h := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  have hge := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) h
  rw [Int.natAbs_natCast] at hge
  exact hs.not_ge (hge.trans (len_one v i))

end Katznelson.Channels
end
