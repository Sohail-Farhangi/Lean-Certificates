module

public import PCoeff.WakeRoll

/-! # A signed number of returns, with any vertical remainder -/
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


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]


theorem signed_roll (Z : Floor W p x z d P) {n : ℤ} (hu : u ∈ Ico 0 (x i))
    (hv : u + n * p.jump x i ∈ Ico 0 (x i)) (y : ℝ) :
    W.V.move (n * height p z i) (P (L p x i+u) y) =
      P (L p x i+(u + n * p.jump x i)) y := by
  rcases le_total 0 n with h|h
  · have he : (n:ℝ) = (n.toNat:ℝ) := by norm_cast; omega
    rw [he] at hv ⊢
    exact roll Z hu hv y
  have he : (n:ℝ) = -((-n).toNat:ℝ) := by norm_cast; omega
  rw [he,neg_mul,W.V.neg,Equiv.symm_apply_eq]
  rw [he] at hv
  have hh : u + -↑(-n).toNat * p.jump x i + ↑(-n).toNat * p.jump x i = u := by ring
  rw [roll Z (N:=(-n).toNat) hv (by rwa [hh]) y,hh]

theorem land (Z : Floor W p x z d P) {n : ℤ} (hu : u ∈ Ico 0 (x i))
    (hv : u + n * p.jump x i ∈ Ico 0 (x i)) (y t : ℝ) :
    W.V.move t (P (L p x i+u) y) =
      P (L p x i+(u+n*p.jump x i)) (y+t-n*height p z i) := by
  rw [← signed_roll Z hu hv,Z.up,Z.up,sub_add_cancel]

end Wake
end Riding
end Defect
end PMix.Fixed
