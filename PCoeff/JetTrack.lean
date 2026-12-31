module

public import PCoeff.WakeTransport

/-! # Tracing a cut along the rightmost orbit up to its first split -/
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


namespace Jet
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}


def Track (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (y c v r : ℝ) :=
  ∀ a ∈ Ico (0:ℝ) r, W.H.move (v-c) (W.V.move a (P (L p x i+c) y)) =
    W.V.move a (P (L p x i+v) y)

def Hit (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (y t u v : ℝ) :=
  ∃ c ∈ Ioc u v, ∃ r ∈ Ioc (0:ℝ) t, ∃ l,
    W.V.move r (P (L p x i+c) y) = P (L p x l) 0 ∧ Track W P p x i y c v r

theorem first (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i))
    (hv : v ∈ Ico 0 (x i)) (hy : 0 ≤ y) : Track W P p x i y u v (height p z i-y) := by
  intro a ha
  rw [Z.up,Z.up]
  have hy' : y+a ∈ Ico 0 (roof p z i) :=
    ⟨add_nonneg hy ha.1,by have hb := ha.2; rw [height_roof] at hb; linarith only [hb]⟩
  simpa only [add_sub_cancel] using Z.along i u (v-u) (y+a) hu (by rwa [add_sub_cancel]) hy'

end Jet
end Riding
end Defect
end PMix.Fixed
