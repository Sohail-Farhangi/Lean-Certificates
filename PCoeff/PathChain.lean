module

public import PCoeff.PathOpen

/-! # Testing every horizontal translate along a short chain -/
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


namespace PathCost
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


theorem Against.scale (ha : Against β s) (n : ℕ) : Against β (n*s) := by
  cases β
  · exact mul_nonneg (Nat.cast_nonneg _) ha
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ha

theorem Open.chain (ho : Open W P p x z l β u y t)
    (Z : Floor W p x z d P) (hd : 0 < d)
    (hx : Independent x) (hg : |p.jump x l| ≤ x l)
    (hf : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x l)) (hy : y ∈ Ico 0 (height p z l))
    (ht : 0 ≤ t) (ha : Against β s) (hw : v ∈ Ico 0 (x l))
    (hm : P (L p x l+u) y ∉ Beam.lapse W |s| t M₂)
    (hn : N ≤ M₂) (he : v = u+N*s) :
    Jet.Clear W P p x l y t 0 v := by
  exact ho.shifted Z hd hx hg hf hu hy ht (by rw [he,add_sub_cancel_left]; exact ha.scale N) hw
    (Wake.shade Z hu hw hy hm hn rfl he)

end PathCost
end Riding
end Defect
end PMix.Fixed
