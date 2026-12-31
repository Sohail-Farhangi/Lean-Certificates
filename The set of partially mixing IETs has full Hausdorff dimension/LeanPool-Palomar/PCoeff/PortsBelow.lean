module

public import PCoeff.PortsThin

/-! # Lower-row expenses and heights for every suffix letter -/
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

theorem Deal.distinct (hj : j ∈ C) : j ≠ i := by
  have hn := T.last.valid.2.1
  rw [T.last.bottom] at hn
  exact fun e ↦ (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 (e ▸ hj)

theorem Deal.suffix_beta (hj : j ∈ C) : beta p x i j = x j := by
  have hh : piece p.bottom x j ⊆ piece p.top x i := T.last.late T.pos hj T.wide
  rw [beta,share,inter_eq_self_of_subset_right hh,piece,Real.volume_real_Ico,
    add_sub_cancel_left,max_eq_left (T.pos _).le]

theorem Deal.suffix_loss (hj : j ∈ C) :
    (height p z j - low p z i j C) * x j ≤ ε := by
  have ht := T.down j
  rw [T.last.after T.pos hj T.wide,T.suffix_beta hj] at ht
  rw [height_eq,dn]
  unfold R at ht
  linarith only [ht]

theorem Deal.height_bound (hf : Solitary p) (hj : j ∈ C) :
    (height p z j - height p z i) * x j ≤ ε := by
  have hl : low p z i j C ≤ height p z i := low_le (height_nn T.room i)
    fun _ hh ↦ (Cord.lower_bound hf T.last hj hh.2).2
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hl _) (T.pos _).le).trans (T.suffix_loss hj)

end Ports

end Riding

end Defect

end PMix.Fixed
