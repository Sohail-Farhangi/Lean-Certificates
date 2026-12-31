module

public import PCoeff.PrincipalMiddle

/-! # Signed sum over the middle letters -/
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

theorem nodup (ht : p.top = U ++ j::(V++[i])) :
    V.Nodup ∧ i ∉ V ∧ j ∉ V := by
  have hn := T.last.valid.1
  rw [ht] at hn
  obtain ⟨hj,h₀⟩ := List.nodup_cons.mp (List.nodup_append.mp hn).2.1
  exact ⟨(List.nodup_append.mp h₀).1,fun hi ↦ h₀.disjoint hi List.mem_cons_self,
    fun h ↦ hj (List.mem_append_left _ h)⟩

theorem middle_signed (ht : p.top = U ++ j::(V++[i])) :
    spanLen C x * |∑ l ∈ V.toFinset, z l| ≤ 6*ε := by
  have he : (∑ l ∈ V.toFinset, z l) = (L p z i - z j) - L p z j := by
    rw [List.sum_toFinset _ (T.nodup ht).1,T.middle_eq ht]
    unfold spanLen
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (spanLen_nonneg C T.pos)).trans ?_
  rw [abs_of_nonneg (show 0 ≤ L p z j from T.room.1 j)]
  linarith only [T.heights.1,T.heights.2.2]

end Principal

end Ports

end Riding

end Defect

end PMix.Fixed
