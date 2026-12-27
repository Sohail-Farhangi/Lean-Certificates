module
public import Revision.AJRetain
public import Revision.ASpecific

/-! The polynomial configuration count is a fixed continuous real-linear readout of the L² product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight
namespace Positive
def JointRoot (F : List Poly) :=
  ∀ m : ℕ, 0 < m → ∃ n : ℤ, ∀ p ∈ F, (m:ℤ) ∣ p.eval n

variable {Z : Process} {A : Set Z.Y}

def product (h : Z.Pos A) (F : List Poly) : Word Z :=
  F.map fun p => (p,⟨A.indicator fun _ => 1,measurable_const.indicator h.1,
    1,fun x => by by_cases hx : x ∈ A <;> simp [hx]⟩)

def events (Z : Process) (A : Set Z.Y) (F : List Poly) (n : ℤ) :=
  {x | x ∈ A ∧ ∀ p ∈ F, Z.R (p.eval n) x ∈ A}

theorem events_m (h : Z.Pos A) (F : List Poly) (n : ℤ) : MeasurableSet (events Z A F n) := by
  rw [show events Z A F n = Z.Part A ((fun p : Poly => fun t : ℤ => p.eval t) '' {p | p ∈ F}) n by
    ext x; simp [events,Process.Part]]
  exact Z.measure_part h ((List.finite_toSet F).image _) _

theorem raw (h : Z.Pos A) (F : List Poly) (n : ℤ) (x : Z.Y) :
    Word.raw (product h (0 :: F)) n x = (events Z A F n).indicator (fun _ => (1 : ℂ)) x := by
  have aux (w : List Poly) : Word.raw (product h w) n x =
      {y | ∀ p ∈ w, Z.R (p.eval n) y ∈ A}.indicator (fun _ => (1 : ℂ)) x := by
    induction w with
    | nil => simp [Word.raw,product,Signal.const]
    | cons p w ih =>
      change Word.raw ((p,_)::product h w) n x = _
      rw [Word.raw_cons,ih]
      simp only [Set.indicator,Set.mem_ofPred_eq,List.forall_mem_cons]
      split_ifs <;> simp_all
  rw [aux]; congr 2
  ext y; simp [Z.zero]

theorem measure (h : Z.Pos A) (F : List Poly) (n : ℤ) :
    Signal.value Z ((product h (0::F)).x n) = Z.μ.real (events Z A F n) := by
  rw [Word.x,Signal.read]
  have he (x : Z.Y) : (Word.raw (product h (0 :: F)) n x).re =
      (events Z A F n).indicator (fun _ => (1 : ℝ)) x := by
    rw [raw]
    by_cases hx : x ∈ events Z A F n <;> simp [hx]
  simp_rw [he]
  rw [integral_indicator (events_m h F n),setIntegral_const,smul_eq_mul,mul_one]
end Positive

end Katznelson.Lifting.Averaging
end
