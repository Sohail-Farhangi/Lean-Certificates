module
public import Szemeredi.GraphAxis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Cumulative motions and exterior actions on the symbolic system -/

namespace Suffix
abbrev Axes (k : ℕ) := Fin k → Gamma

variable {k d : ℕ}

theorem shift_mul (a b : Axes k) (x : ShiftSpace k) :
    symShift (a*b) x = symShift a (symShift b x) := by
  funext t
  simp only [symShift,mul_assoc]

theorem shift_one (x : ShiftSpace k) : symShift 1 x = x := by
  funext t
  simp only [symShift,mul_one]

def cut (k a : ℕ) : Axes k →* Axes k where
  toFun b j := if j.val < a then b j else 1
  map_one' := by ext; simp
  map_mul' b c := by funext i; by_cases hi : i.val < a <;> simp [hi]

theorem truncate (a : ℕ) (b : Axes k) : cut k (a+1) (cut k a b) = cut k a b := by
  funext i
  change (if i.val < a+1 then if i.val < a then b i else 1 else 1) = _
  by_cases hi : i.val < a
  · simp [hi,Nat.lt_succ_of_lt hi,cut]
  · simp [hi,cut]

def axis (k a : ℕ) (g : Gamma) : Axes k := fun i => if i.val = a then g else 1

theorem inserted (a : ℕ) (g : Gamma) : cut k (a+1) (axis k a g) = axis k a g := by
  funext i
  by_cases hi : i.val = a <;> simp [cut,axis,hi]

def active (k a b : ℕ) (g : Gamma) : Axes k :=
  fun i => if a ≤ i.val ∧ i.val < a+b then g else 1

theorem active_mul (a b : ℕ) (g h : Gamma) :
    active k a b (g*h) = active k a b g * active k a b h := by
  funext i
  simp only [active,Pi.mul_apply]
  split <;> simp

theorem active_zero (a : ℕ) (g : Gamma) : active k a 0 g = 1 := by
  funext i
  simp [active]

theorem grow (a b : ℕ) (g : Gamma) :
    active k a (b+1) g = active k (a+1) b g * axis k a g := by
  funext i
  simp only [active,axis,Pi.mul_apply]
  by_cases hi : i.val = a
  · simp [hi]
  · rw [ite_eq_right hi,mul_one]
    congr 1
    exact propext (by omega)

theorem commute (a b : ℕ) (g : Gamma) (h : Axes k) :
    active k a b g * cut k a h = cut k a h * active k a b g := by
  funext i
  by_cases hi : i.val < a
  · simp [cut,active,hi,not_le.mpr hi]
  · simp [cut,hi]

def motion (k d a b : ℕ) : Motions Gamma (Fin d) (ShiftSpace k) where
  move i g := symShift (active k a (i.val+b) g)
  comp i g h x := by rw [active_mul,shift_mul]
  measurable _ _ := (continuous_symShift _).measurable

def outside (k a : ℕ) (h : Axes k) := symShift (cut k a h)

theorem switch (a : ℕ) (i : Fin d) (g : Gamma) (x : ShiftSpace k) :
    (motion k d a 1).move i g x =
    (motion k d (a+1) 0).move i g (symShift (axis k a g) x) := by
  simp only [motion,Nat.add_zero,grow,shift_mul]

theorem interchangeable (a b : ℕ) (i : Fin d) (g : Gamma) (h : Axes k) (x : ShiftSpace k) :
    (motion k d a b).move i g (outside k a h x) =
      outside k a h ((motion k d a b).move i g x) := by
  simp only [motion,outside,← shift_mul,commute]

theorem endpoint (i : Fin (k+1)) (g : Gamma) :
    (motion k (k+1) 0 0).move i g = symShift (prefixMap i g) := by
  change symShift (active k 0 (i.val+0) g) = _
  unfold prefixMap active
  simp

end Suffix
end Szemeredi.Graph
