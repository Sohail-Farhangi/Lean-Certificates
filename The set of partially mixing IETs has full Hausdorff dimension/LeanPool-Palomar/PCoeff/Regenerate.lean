module

public import PCoeff.Law

/-! # Regenerating futures at a finite cut -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Law ι} {L : ℝ}


/-- Retain the prefix of a and use the future of i. -/
structure Cut (P : Law ι) where
  put : ι → ι → ι
  stable : ∀ f : ι → ℝ, P.avg f = P.avg fun a ↦ P.avg fun i ↦ f (put a i)
  forget : ∀ a i, put (put a i) = put a

theorem Law.congr (P : Law ι) {f g : ι → ℝ} (h : ∀ i, f i = g i) :
    P.avg f = P.avg g := congrArg _ (funext h)

theorem Law.event (P : Law ι) (s : Set ι) (z : ℝ) :
    P.avg (fun i ↦ if i ∈ s then z else 0) = P.prob s * z := by
  rw [Law.prob,← P.right]
  exact P.congr fun i ↦ by by_cases h : i ∈ s <;> simp [h]

namespace Cut
variable (A : Cut P) (U : Set ι) (F : ι → ι → ℝ)

def piece (i j : ι) := if i ∈ U ∧ A.put i = A.put j then F i j else 0
def kernel (a i j : ι) := if a ∈ U then F (A.put a i) (A.put a j) else 0
def weight (a : ι) := P.prob {i | A.put a = A.put i}

theorem resample (G : ι → ι → ℝ) :
    P.avg (fun i ↦ P.avg (G i)) =
      P.avg fun a ↦ P.avg fun b ↦ P.avg fun i ↦ P.avg fun j ↦ G (A.put a i) (A.put b j) := by
  rw [A.stable (fun i ↦ P.avg (G i))]
  refine P.congr fun a ↦ ?_
  rw [P.swap P (fun b i ↦ P.avg fun j ↦ G (A.put a i) (A.put b j))]
  exact P.congr fun i ↦ A.stable _
end Cut

end Radial

end PMix.Fixed
