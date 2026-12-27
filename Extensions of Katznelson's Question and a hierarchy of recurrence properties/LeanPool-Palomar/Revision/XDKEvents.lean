module
public import Revision.XDKMean

/-! The shifted intersection identity for progressions, including time zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

open Lifting
variable (Z : Process)

def hits (s : ℕ) (A : ℕ → Set Z.Y) (n : ℤ) :=
  {x | ∀ i ≤ s, Z.R (i*n) x ∈ A i}

def tailHits (s : ℕ) (A : ℕ → Set Z.Y) (n : ℤ) :=
  {x | ∀ i ≤ s, Z.R ((i+1:ℤ)*n) x ∈ A (i+1)}

def pair (A : ℕ → Set Z.Y) (a b : ℤ) (i : ℕ) :=
  (Z.R ((i+1:ℤ)*a) ⁻¹' A (i+1)) ∩ (Z.R ((i+1:ℤ)*b) ⁻¹' A (i+1))

variable {Z} {A : ℕ → Set Z.Y}

theorem pair_meas (hA : ∀ i, MeasurableSet (A i)) (a b : ℤ) (i : ℕ) :
    MeasurableSet (pair Z A a b i) :=
  ((Z.mp _).measurable (hA _)).inter ((Z.mp _).measurable (hA _))

theorem hits_meas (s : ℕ) (hA : ∀ i, MeasurableSet (A i)) (n : ℤ) :
    MeasurableSet (hits Z s A n) := by
  rw [hits,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun _ => (Z.mp _).measurable (hA _)

theorem tail_meas (s : ℕ) (hA : ∀ i, MeasurableSet (A i)) (n : ℤ) :
    MeasurableSet (tailHits Z s A n) := by
  rw [tailHits,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun _ => (Z.mp _).measurable (hA _)

theorem hits_succ (s : ℕ) (n : ℤ) :
    hits Z (s+1) A n = A 0 ∩ tailHits Z s A n := by
  ext x
  constructor
  · intro h
    exact ⟨by simpa [Z.zero] using h 0 (by omega),
      fun i hi => by simpa only [Nat.cast_add,Nat.cast_one] using h (i+1) (by omega)⟩
  rintro ⟨h0,h⟩ (_|i) hi
  · simpa [Z.zero] using h0
  · simpa only [Nat.cast_succ] using h i (by omega)

theorem cancel (s : ℕ) (a b n : ℤ) :
    tailHits Z s A (n+a) ∩ tailHits Z s A (n+b) =
      Z.R n ⁻¹' hits Z s (pair Z A a b) n := by
  have e (c : ℤ) (i : ℕ) (x : Z.Y) :
      Z.R ((i+1:ℤ)*c) (Z.R (i*n) (Z.R n x)) = Z.R ((i+1:ℤ)*(n+c)) x := by
    rw [← Z.add,← Z.add]; congr 2; ring
  ext x
  simp only [tailHits, hits, pair, mem_inter_iff, mem_ofPred_eq, Set.mem_preimage, e]
  exact ⟨fun h i hi => ⟨h.1 i hi,h.2 i hi⟩,
    fun h => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩⟩

end Katznelson.Steps.Bands
end
