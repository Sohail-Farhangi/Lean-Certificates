module

public import RankOne.Recipe
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Record tower starts at all times

A point of X gives one bit for every time in ℤ and tower in ℕ. The
shift is a measurable bijection. Each fixed separation or cutting rule
depends on finitely many bits, so its probability varies continuously
with the probability measure in the weak topology.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- A bit records the start of a copy of tower s at time k. -/
abbrev X := ℤ → ℕ → Bool

def shift (k : ℤ) (x : X) : X := fun t ↦ x (t+k)

@[simp] lemma shift_zero (x : X) : shift 0 x = x := by
  ext t s
  simp [shift]

lemma shift_add (k l : ℤ) (x : X) : shift (k+l) x = shift k (shift l x) := by
  ext t s
  simp [shift,add_assoc]

@[simp] lemma shift_left (k : ℤ) (x : X) : shift (-k) (shift k x) = x := by
  rw [← shift_add,neg_add_cancel,shift_zero]

@[simp] lemma shift_right (k : ℤ) (x : X) : shift k (shift (-k) x) = x := by
  rw [← shift_add,add_neg_cancel,shift_zero]

@[fun_prop] theorem shift_cont (k : ℤ) : Continuous (shift k) :=
  continuous_pi fun _ ↦ continuous_apply _

def move : X ≃ᵐ X where
  toFun := shift 1
  invFun := shift (-1)
  left_inv := shift_left _
  right_inv := shift_right _
  measurable_toFun := (shift_cont _).measurable
  measurable_invFun := (shift_cont _).measurable

lemma move_iter (n : ℕ) : move^[n] = shift n := by
  induction n with
  | zero => ext x t s; simp
  | succ n ih =>
    rw [Function.iterate_succ,ih,Nat.cast_succ]
    ext x t s
    rw [shift_add,Function.comp_apply]
    rfl

def mark (s : ℕ) (i : ℤ) : Set X := {x | x (-i) s = true}

lemma mark_clopen (s : ℕ) (i : ℤ) : IsClopen (mark s i) := by
  have h : IsClopen ({true} : Set Bool) := ⟨isClosed_discrete _, isOpen_discrete _⟩
  exact h.preimage ((continuous_apply s).comp (continuous_apply (-i)))

lemma mark_meas (s : ℕ) (i : ℤ) : MeasurableSet (mark s i) :=
  (mark_clopen s i).isOpen.measurableSet

lemma mark_shift (s : ℕ) (i k : ℤ) (x : X) :
    shift k x ∈ mark s i ↔ x ∈ mark s (i-k) := by
  simp [mark,shift,sub_eq_add_neg,add_comm]

/-- Continuity on clopens suffices to pass all the tower identities
and lower bounds to a single limit of probability measures. -/
lemma clopen_prob {D : Set X} (hd : IsClopen D) :
    Continuous (fun p : ProbabilityMeasure X ↦ (p : Measure X).real D) := by
  let f : C(X,ℝ) := ⟨D.indicator 1,hd.continuous_indicator continuous_const⟩
  have he : (fun p : ProbabilityMeasure X ↦ (p : Measure X).real D) =
      fun p : ProbabilityMeasure X ↦ ∫ x, f x ∂(p:Measure X) :=
    funext fun p ↦ (integral_indicator_one hd.isOpen.measurableSet).symm
  rw [he]
  exact ProbabilityMeasure.continuous_integral_continuousMap f

namespace Recipe
variable (R : Recipe)

def separated (s : ℕ) : Set X :=
  {x | ∀ i j : Fin (R.h s), x ∈ mark s i.val → x ∈ mark s j.val → i = j}

def copied (s : ℕ) : Set X :=
  {x | x ∈ mark s 0 ↔ ∃ j, x ∈ mark (s+1) (R.base s j)}

lemma separated_clopen (s : ℕ) : IsClopen (R.separated s) := by
  classical
  have he : R.separated s =
      ⋂ i : Fin (R.h s), ⋂ j : Fin (R.h s),
        if i = j then univ else (mark s i.val ∩ mark s j.val)ᶜ := by
    ext x
    simp only [separated,mem_ofPred_eq,mem_iInter]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    split <;> simp_all [imp_iff_not_or]
  rw [he]
  apply isClopen_iInter_of_finite
  intro i
  apply isClopen_iInter_of_finite
  intro j
  split
  · exact isClopen_univ
  · exact ((mark_clopen _ _).inter (mark_clopen _ _)).compl

lemma copied_clopen (s : ℕ) : IsClopen (R.copied s) := by
  let D := ⋃ j, mark (s+1) (R.base s j)
  have hd : IsClopen D := isClopen_iUnion_of_finite fun _ ↦ mark_clopen _ _
  have he : R.copied s = (mark s 0 ∩ D) ∪ ((mark s 0)ᶜ ∩ Dᶜ) := by
    ext x
    simp only [copied,D,mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion]
    tauto
  rw [he]
  exact ((mark_clopen s 0).inter hd).union ((mark_clopen s 0).compl.inter hd.compl)

structure Realization where
  μ : Measure X
  prob : IsProbabilityMeasure μ
  pres : ∀ k, MeasurePreserving (shift k) μ μ
  unique : ∀ s, ∀ᵐ x ∂μ, x ∈ R.separated s
  copy : ∀ s, ∀ᵐ x ∂μ, x ∈ R.copied s
  large : ∀ s, 1-rate s ≤ (R.h s:ℝ) * μ.real (mark s 0)

attribute [instance] Realization.prob

end Recipe
end RankOne
