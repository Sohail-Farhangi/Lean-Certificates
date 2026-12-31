module

public import PCoeff.PrincipalExterior
public import PCoeff.PrincipalPair

/-! # The extra suffix letters have small total suspension -/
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

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}

variable {δ : ℝ} {S : Finset (Fin k)}

namespace Principal
variable (T : Principal p x z i j B C ε)
include T

theorem suffix_list : C.Nodup ∧ i ∉ C := by
  have hn := T.last.valid.2.1
  rw [T.last.bottom] at hn
  exact (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).symm

theorem suffix_signed :
    spanLen C x * |∑ l ∈ C.toFinset.erase j, z l| ≤ 5*ε := by
  have he : (∑ l ∈ C.toFinset.erase j, z l) = height p z i - z j := by
    rw [T.last.height,spanLen,← List.sum_toFinset _ T.suffix_list.1]
    exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (List.mem_toFinset.mpr T.seen))
  rw [he,height_roof,roof,show L p z i - R p z i - z j =
    (L p z i - z j) + -R p z i by ring]
  have h₀ := spanLen_nonneg C T.pos
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) h₀).trans ?_
  rw [abs_of_nonneg (show 0 ≤ -R p z i from T.room.2 i)]
  linarith only [T.heights.2.1,T.heights.2.2]

end Principal

end Ports

end Riding

end Defect

end PMix.Fixed
