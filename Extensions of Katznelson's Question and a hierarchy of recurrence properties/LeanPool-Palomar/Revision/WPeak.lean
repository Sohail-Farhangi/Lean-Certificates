module
public import Revision.MProcess
public import Revision.RVisits

/-! Elementary maximal lemma for continuous observations on a compact flow: the running peak. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] (T : System X) (f : X → ℝ)

def peak : ℕ → X → ℝ
  | 0,_ => 0
  | n+1,x => max 0 (f x + peak n (T 1 x))

theorem peak_nonneg (n : ℕ) (x : X) : 0 ≤ peak T f n x := by
  cases n
  · exact le_rfl
  · exact le_max_left _ _

theorem peak_mono (x : X) : Monotone (fun n => peak T f n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact peak_nonneg T f 1 x
  | succ n ih =>
    exact max_le_max (le_refl 0) (add_le_add (le_refl (f x)) (ih (T 1 x)))

theorem peak_cont (hf : Continuous f) (n : ℕ) : Continuous (peak T f n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_const.max (hf.add (ih.comp (T.cont 1)))

def high (n : ℕ) : Set X := {x | 0 < peak T f n x}

theorem peak_cut (n : ℕ) (x : X) :
    peak T f n x - peak T f n (T 1 x) ≤ (high T f n).indicator f x := by
  by_cases hx : x ∈ high T f n
  · have hh := peak_mono T f x (Nat.le_succ n)
    have hp : 0 < peak T f n x := hx
    change peak T f n x ≤ max 0 (f x + peak T f n (T 1 x)) at hh
    rw [Set.indicator_of_mem hx]
    exact sub_le_iff_le_add.mpr ((le_max_iff.mp hh).resolve_left hp.not_ge)
  · rw [Set.indicator_of_notMem hx]
    exact sub_nonpos.mpr ((not_lt.mp hx).trans (peak_nonneg T f n _))

end Generic

end Katznelson.Lifting
end
