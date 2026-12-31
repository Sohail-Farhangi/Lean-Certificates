module

public import PCoeff.PortsFee

/-! # The agreement loss is the sum of geometric and path charges -/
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


def loss (p : Rows (Fin k)) (x z : Fin k → ℝ) (i : Fin k) (C : List (Fin k)) :=
  height p z ⬝ᵥ x - tableScore p x z i C

theorem fee_sum (hp : p.Valid) (hx : ∀ l, 0 < x l) (z : Fin k → ℝ) (i : Fin k)
    (C : List (Fin k)) :
    ∑ j, fee p x z i j C =
      weight p x z (piece p.top x i) - tableScore p x z i C := by
  simp only [fee,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,alpha_total hp hx]
  rw [Edge.weight,top_charge hp hx]
  unfold tally tableScore high low beta alpha L R dn
  simp only [mul_comm]
  ring

theorem loss_sum (hp : p.Valid) (hx : ∀ l, 0 < x l) (z : Fin k → ℝ) (i : Fin k)
    (C : List (Fin k)) :
    loss p x z i C =
      (∑ j, burden p i x z j) + ∑ j, fee p x z i j C := by
  rw [loss,burden_sum hx,fee_sum hp hx,Hinge.cell]
  ring

theorem expense (hp : p.Valid) (hx : ∀ l, 0 < x l) (hz : z ∈ cone p)
    (h : loss p x z i C ≤ ε) (j : Fin k) :
    burden p i x z j + fee p x z i j C ≤ ε := by
  rw [loss_sum hp hx] at h
  apply le_trans _ h
  apply add_le_add
  · exact Finset.single_le_sum (fun l _ ↦ burden_pos hz x i l) (Finset.mem_univ _)
  exact Finset.single_le_sum (fun l _ ↦ fee_nn hz x i l C) (Finset.mem_univ _)

end Ports

end Riding

end Defect

end PMix.Fixed
