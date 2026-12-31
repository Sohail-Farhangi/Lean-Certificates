module

public import PCoeff.PortsCoord

/-! # Uniform control away from a principal return -/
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

variable (T : Deal p x z i B C ε)

include T

theorem Deal.suffix_width (hj : j ∈ C) : x j ≤ spanLen C x := by
  have he := one_le hj
  rw [span_vector]
  exact (le_mul_of_one_le_right (T.pos _).le he).trans
    (Finset.single_le_sum (f:=fun l ↦ x l * vector C l)
      (fun l _ ↦ mul_nonneg (T.pos _).le (counts_nn ..)) (Finset.mem_univ _))

theorem Deal.products (hf : Solitary p) (hj : j ≠ i) (ha : 0 ≤ a)
    (hs : j ∈ C → height p z i * x j ≤ a) :
    height p z j * x j ≤ ε+a ∧ |z j| * x j ≤ ε+2*a := by
  have hu : -height p z j ≤ z j := by
    rw [height_roof,roof]
    linarith only [T.signed_above hj,show 0 ≤ -R p z j from T.room.2 j]
  have hp := (T.pos j).le
  have hr : -R p z j ≤ height p z j := by
    rw [height_roof,roof]
    linarith only [show 0 ≤ L p z j from T.room.1 j]
  have hh : height p z j * x j ≤ ε+a := by
    by_cases h : j ∈ C
    · linarith only [T.height_bound hf h,hs h]
    · exact (T.before_area (T.outside hj h)).trans (le_add_of_nonneg_right ha)
  refine ⟨hh,?_⟩
  rw [← abs_of_nonneg hp,← abs_mul,abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hu hp,hh,ha]
  by_cases h : j ∈ C
  · linarith only [mul_le_mul_of_nonneg_right ((T.signed_suffix h).trans
      (add_le_add_left hr _)) hp,hh,hs h]
  · linarith only [mul_le_mul_of_nonneg_right
      ((T.signed_before (T.outside hj h)).trans hr) hp,hh,ha]

end Ports

end Riding

end Defect

end PMix.Fixed
