module

public import PCoeff.RidingAgree

/-! # Reading the prefix vector in width order -/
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


theorem prior_check (hn : B.Nodup) (hf : ∀ i, i ∈ B)
    (hx : ∀ i, 0 < x i) (i j : Fin k) :
    vector (prior j B) i = if position B x i < position B x j then 1 else 0 := by
  have he := prior_span B (Pi.single i 1) j
  rw [single_dotProduct,one_mul] at he
  rw [he]
  have hr := rank0 hn (fun l ↦ (hx l).le) (hf i) (hf j)
  rcases hr with h|⟨h,h'⟩
  · rw [h]
    rw [ite_eq_right]
    intro hl
    have hne : i ≠ j := by rintro rfl; exact (lt_irrefl _ hl)
    have hh := order_pair B hn (hf i) (hf j)
    rw [h,ite_eq_right hne,zero_add] at hh
    have ht := (rank0 hn (fun l ↦ (hx l).le) (hf j) (hf i)).resolve_left
      (by rw [hh]; norm_num)
    linarith only [ht.2,hl,hx j]
  rw [h,ite_eq_left (by linarith only [h',hx i] : position B x i < position B x j)]

end Barrier

end Riding

end Defect

end PMix.Fixed
