module

public import PCoeff.StraitBarrier
public import PCoeff.StraitUnshade

/-! # The fraction of a column covered by unsuccessful offsets -/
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


namespace Strait
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}


omit [IsFiniteMeasure μ]

def dimmed (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) (s t : ℝ) (N : ℕ) :=
  shaded (x l) (p.jump x l) (Gust.lanes W P p x l s t (x l/4) N)

include hm in
theorem dimmed_meas (W : Axes μ) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) (s t : ℝ) (N : ℕ) :
    MeasurableSet (dimmed W P p x l s t N) :=
  shaded_meas _ _ (Gust.measurable_lanes hm ..)

theorem dimmed_price [StandardBorelSpace X] (Z : Floor W p x z d P)
    (hA : Calibrated Z hm K) (hK : 0 ≤ K)
    (hg : 4*|p.jump x l| ≤ x l) (hg' : 0 < |p.jump x l|)
    (hs : 4*(N*|s|) ≤ x l) (he : error W s t ≤ e) :
    K * μ.real (inside P p x z l (dimmed W P p x l s t N)) ≤ 40*K*N*e := by
  rw [Meter.area hA (dimmed_meas (hm:=hm) ..) inter_subset_left]
  have hg₀ : |p.jump x l| ≤ x l := by linarith only [hg,hg']
  have hh := shaded_size hg' hg₀ (Ferry.finite_lanes W P p x l s t (x l/4) N)
  have h := Ferry.bill Z hA hK hg hg' hs he
  have hb := Z.widths l
  have hz := Z.high l
  refine (mul_le_mul_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_left h (by positivity))) hz.le).trans ?_
  unfold Ferry.price
  apply le_of_eq
  field_simp
  ring

end Strait
end Riding
end Defect
end PMix.Fixed
