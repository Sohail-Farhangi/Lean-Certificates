module

public import PCoeff.PortsCaps

/-! # The contribution lost on each overlap -/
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


def beta (p : Rows (Fin k)) (x : Fin k → ℝ) (i j : Fin k) :=
  share (piece p.top x i) (piece p.bottom x j)

def fee (p : Rows (Fin k)) (x z : Fin k → ℝ) (i j : Fin k) (C : List (Fin k)) :=
  alpha p x i j * (L p z i - high p z i j C) +
  beta p x i j * (-R p z j - low p z i j C)

theorem fee_nn (hz : z ∈ cone p) (x : Fin k → ℝ) (i j : Fin k) (C : List (Fin k)) :
    0 ≤ fee p x z i j C :=
  add_nonneg (mul_nonneg measureReal_nonneg (sub_nonneg.mpr (high_cap hz _)))
    (mul_nonneg measureReal_nonneg (sub_nonneg.mpr (low_cap hz _ _)))

theorem top_charge (hp : p.Valid) (hx : ∀ l, 0 < x l) (z : Fin k → ℝ) (i : Fin k) :
    tally (piece p.top x i) p.top x (Suspend.up p z) = L p z i * x i := by
  unfold tally
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [share,Set.inter_self,piece,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left (hx i).le]
    rfl
  intro j _ hj
  have he : piece p.top x i ∩ piece p.top x j = ∅ :=
    eq_empty_of_forall_notMem fun _ h ↦ hj (piece_unique hx h.2 h.1 (hp.2.2 j).1 (hp.2.2 i).1)
  rw [share,he,measureReal_empty,mul_zero]

end Ports

end Riding

end Defect

end PMix.Fixed
