module

public import PCoeff.PaneBlock

/-! # The area of a point event in absolute rectangle coordinates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Stamp

open Prism.Hinge.Strand Prism.Hinge.Thread
variable {l : List (Arrow (Fin k))} {p₁ : Rows (Fin k)}

namespace Pane
variable {I J : Set (ℝ × ℝ)} {r₁ t₁ r₂ t₂ : ℝ}


def read (I : Set (ℝ × ℝ)) (p : Rows (Fin k)) (x z : Fin k → ℝ) (i : Fin k) :=
  extent I (L p x i) 0 (x i) (roof p z i)

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem read_eq (Z : Floor W p x z d P) (hm : Measurable (Function.uncurry P)) (i : Fin k)
    (A : Set X) :
    volume.real ((cell Z hm i).pull A) = read (Function.uncurry P ⁻¹' A) p x z i := by
  let J := {q : ℝ × ℝ | P (L p x i+q.1) q.2 ∈ A}
  have he : (cell Z hm i).pull A = block 0 0 (x i) (roof p z i) ∩ J := by
    change (Ico 0 (x i) ×ˢ Ico 0 (height p z i)) ∩ J = _
    rw [height_roof,block,zero_add,zero_add]
  rw [he]
  apply equal (I:=J) (r₁:=0) (t₁:=0)
  intro u _ y _
  simp [J]

theorem sum_eq {f g : Fin k → ℝ} (hne : i ≠ j)
    (hab : f i + f j = g i + g j)
    (h : ∀ m, m ≠ i → m ≠ j → f m = g m) :
    ∑ m, f m = ∑ m, g m := by
  have hi : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
  have hj := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hi,← Finset.add_sum_erase _ _ hi,
    ← Finset.add_sum_erase _ _ hj,← Finset.add_sum_erase _ _ hj,
    ← add_assoc,← add_assoc,hab]
  congr 1
  exact Finset.sum_congr rfl fun m hm ↦
    h m (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 (Finset.mem_erase.mp hm).1

end Pane

end Stamp

end Defect

end PMix.Fixed
