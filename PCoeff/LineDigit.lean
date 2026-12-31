module

public import PCoeff.LineBase

/-! # Counting the available lattice vectors by a finite alphabet -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}


def digit (n : ℕ) (a : Fin k → ℤ) (ha : Bound n a) : Fin k → Fin (2*n+1) :=
  fun i ↦ ⟨(a i + n).toNat,by
    have hh := abs_le.mp (ha i)
    omega⟩

theorem digit_inj (ha : Bound n a) (hb : Bound n b)
    (h : digit n a ha = digit n b hb) : a = b := by
  funext i
  have he : (a i + n).toNat = (b i + n).toNat := congrArg Fin.val (congrFun h i)
  have h₁ := abs_le.mp (ha i)
  have h₂ := abs_le.mp (hb i)
  omega

theorem count_lines {α : Type} {D : Finset α} (R : α → (Fin k → ℝ) → ℝ)
    (h : ∀ j ∈ D, Line n (R j)) (x : Fin k → ℝ)
    (he : ∀ i ∈ D, ∀ j ∈ D, R i x = R j x → i = j) :
    D.card ≤ (2*n+1)^k := by
  choose f hf hg using fun i : D ↦ (h i.val i.property).rep x
  let F (i : D) := digit n (f i) (hf i)
  have hi : Function.Injective F := by
    intro i j hij
    have hh := digit_inj (hf i) (hf j) hij
    exact Subtype.ext (he i i.property j j.property (by rw [hg i,hg j,hh]))
  simpa using Fintype.card_le_of_injective F hi

end Pencil

end PMix.Fixed
