module

public import PCoeff.BarrierPrior

/-! # Nonnegative prefix mass and its vanishing -/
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

namespace Barrier
open Prism.Shape
variable {l h : Fin k}


theorem starts (hn : B.Nodup) (hf : ∀ i, i ∈ B)
    (hx : ∀ i, 0 < x i) (hv : ∀ i, 0 ≤ f i) (hi : 0 < f i)
    (hb : position B x i < position B x j) : 0 < position B f j := by
  rw [← prior_span]
  have hh := Finset.single_le_sum (f:=fun a ↦ f a * vector (prior j B) a)
    (s:=Finset.univ) (fun a _ ↦ mul_nonneg (hv a) (counts_nn _ _)) (Finset.mem_univ i)
  rw [prior_check hn hf hx,ite_eq_left hb,mul_one] at hh
  exact hi.trans_le hh

theorem blank_prefix (hn : B.Nodup) (hf : ∀ i, i ∈ B)
    (hx : ∀ i, 0 < x i) (hm : ∀ i ∈ V, position B x j ≤ position B x i) :
    position B (vector V) j = 0 := by
  rw [← prior_span,dotProduct_comm,← span_vector]
  have hg := spanLen_congr (a:=V) (x:=vector (prior j B)) (y:=fun _ ↦ (0 : ℝ))
    (fun i hi ↦ (prior_check hn hf hx i j).trans (ite_eq_right (hm i hi).not_gt))
  rw [hg]
  simp [spanLen]

theorem one_le {i : Fin k} (hi : i ∈ U) : 1 ≤ vector U i := by
  induction U with
  | nil => simp at hi
  | cons j U ih =>
    rw [cons_vector,Traverse.Region.vector_one,Pi.add_apply]
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [Pi.single_eq_same]
      exact le_add_of_nonneg_right (counts_nn _ _)
    exact le_add_of_nonneg_of_le (by by_cases he : i = j <;> simp [he]) (ih hi)

end Barrier

end Riding

end Defect

end PMix.Fixed
