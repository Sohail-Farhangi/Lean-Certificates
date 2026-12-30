module

public import Sharp.BooleanBlocks
public import Sharp.Phases

/-! # All sign characters of the Boolean group and the optimal atom bound -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate

/-- The Pontryagin dual in coordinates. -/
abbrev BoolDual := ℕ → Bit

def pairBit (g : BoolGroup) (ω : BoolDual) : Bit :=
  g.sum fun j a => a * ω j

def chi (g : BoolGroup) (ω : BoolDual) : ℝ := sgn (pairBit g ω)

@[simp] theorem pairBit_zero (ω : BoolDual) : pairBit 0 ω = 0 :=
  Finsupp.sum_zero_index

theorem pairBit_add (g h : BoolGroup) (ω : BoolDual) :
    pairBit (g+h) ω = pairBit g ω + pairBit h ω :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)

theorem pairBit_meas (g : BoolGroup) : Measurable (pairBit g) := by
  unfold pairBit Finsupp.sum
  exact Finset.measurable_sum _ (fun i _ => (Measurable.of_discrete (f := fun b => g i * b)).comp (measurable_pi_apply i))

theorem chi_meas (g : BoolGroup) : Measurable (chi g) :=
  (Measurable.of_discrete (f := sgn)).comp (pairBit_meas g)

theorem chi_add (g h : BoolGroup) (ω : BoolDual) :
    chi (g+h) ω = chi g ω * chi h ω := by
  rw [chi, pairBit_add, sgn_add]; rfl

theorem bool_neg (g : BoolGroup) : -g = g := by
  exact neg_eq_iff_add_eq_zero.mpr (by ext j; simp)

theorem boolean_phases : Phases (fun g ω => (chi g ω : ℂ)) where
  meas := fun g => Complex.continuous_ofReal.measurable.comp (chi_meas g)
  unit := fun g ω => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_sgn _
  zero := fun ω => by simp [chi]
  diff := fun g h ω => by
    rw [sub_eq_add_neg, bool_neg, chi_add, Complex.ofReal_mul, Complex.conj_ofReal]

theorem chi_trivial (g : BoolGroup) : chi g 0 = 1 := by
  simp [chi,pairBit,Finsupp.sum]

theorem sgn_sum {ι : Type*} (S : Finset ι) (f : ι → Bit) :
    sgn (∑ j ∈ S, f j) = ∏ j ∈ S, sgn (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgn_add, ih]

theorem chi_block (i : ℕ) (x : Cube (blockAt i).n) (ω : BoolDual) :
    chi (insertBlock i x) ω = wal x (fun j => ω (Nat.pair i j)) := by
  unfold chi pairBit insertBlock wal
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul ..), sgn_sum]
  exact prod_congr rfl (fun j _ => congrArg sgn (Finsupp.sum_single_index (zero_mul _)))

/-- The atom part of Remark B.3; every probability law on the character product is allowed. -/
theorem boolean_atom_optimal {s : ℝ} {R : Set BoolGroup} (hs : 2 < s)
    (hn : GroupNice R s) (ν : Measure BoolDual) [IsProbabilityMeasure ν]
    (hz : ∀ r ∈ R, (∫ ω, chi r ω ∂ν) = 0) :
    ν.real {0} ≤ beta s := by
  apply boolean_phases.optimal (measurableSet_singleton 0) _ _ hs hn
  · rintro ω rfl g
    simp [chi_trivial]
  · intro r hr
    rw [integral_complex_ofReal, hz _ hr, Complex.ofReal_zero]

end Sharp
