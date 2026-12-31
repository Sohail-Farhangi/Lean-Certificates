module

public import PCoeff.PrincipalHit

/-! # Pinning the two principal suspension coordinates -/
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

theorem transfer (ha : 0 ≤ a) (hb : alpha p x i j * a ≤ b) : spanLen C x * a ≤ 2*b :=
  (mul_le_mul_of_nonneg_right T.main.le ha).trans (by rw [mul_assoc]; gcongr)

theorem heights :
    spanLen C x * L p z j ≤ 2*ε ∧ spanLen C x * (-R p z i) ≤ ε ∧
      spanLen C x * |L p z i - z j| ≤ 4*ε := by
  refine ⟨?_,(mul_comm ..).trans_le T.toDeal.winner,?_⟩
  · have hh := T.toDeal.top T.ne
    have hl := mul_le_mul_of_nonneg_right T.close_width.2.le
      (show 0 ≤ L p z j from T.room.1 j)
    linarith only [hl,hh]
  rw [abs_sub_comm]
  have hh := T.toDeal.signed_all T.full T.seen
    (T.toDeal.level (List.ne_nil_of_mem T.seen)) T.start
  exact (T.transfer (abs_nonneg _) hh).trans_eq (by ring)

theorem signed_pin : |z i| ≤ height p z i :=
  T.toDeal.pin (List.ne_nil_of_mem T.seen) T.start

theorem signed_pair : |z j| ≤ 2 * height p z i := by
  have hh := T.toDeal.signed_all T.full T.seen
    (T.toDeal.level (List.ne_nil_of_mem T.seen)) T.start
  have ht := lt_of_mul_lt_mul_left (hh.trans_lt T.high.2)
    (show 0 ≤ alpha p x i j from measureReal_nonneg)
  rw [height_roof,roof,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
  constructor <;> linarith only [h₁,h₂,show 0 ≤ -R p z i from T.room.2 i]

end Principal

end Ports

end Riding

end Defect

end PMix.Fixed
