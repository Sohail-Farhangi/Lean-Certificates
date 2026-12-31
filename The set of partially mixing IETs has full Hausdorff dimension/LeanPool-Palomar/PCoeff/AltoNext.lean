module

public import PCoeff.AltoTouch

/-! # Covering arrivals by sampling once per height -/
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


namespace Alto
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}


theorem next (hτ : 0 < τ) (hr : r ∈ Icc 0 t) :
    ∃ n ∈ Finset.range (⌈t/τ⌉₊+1), (n:ℝ)*τ-r ∈ Ico 0 τ := by
  have hn := (div_le_iff₀ hτ).mp (Nat.le_ceil (r/τ))
  have hk := Nat.ceil_mono (div_le_div_of_nonneg_right hr.2 hτ.le)
  have h' : (⌈r/τ⌉₊:ℝ) < r/τ+1 :=
    Nat.ceil_lt_add_one (div_nonneg hr.1 hτ.le)
  have h₁ := (lt_div_iff₀ hτ).mp (show (⌈r/τ⌉₊:ℝ)-1 < r/τ by linarith only [h'])
  exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),sub_nonneg.mpr hn,
    by linarith only [h₁]⟩

theorem price (hτ : 0 < τ) (ht : 0 ≤ t) :
    ((⌈t/τ⌉₊+1:ℕ):ℝ)*τ ≤ t+2*τ := by
  have h' : (⌈t/τ⌉₊:ℝ) < t/τ+1 :=
    Nat.ceil_lt_add_one (div_nonneg ht hτ.le)
  have h₁ := (lt_div_iff₀ hτ).mp (show (⌈t/τ⌉₊:ℝ)-1 < t/τ by linarith only [h'])
  push_cast
  linarith only [h₁]

end Alto
end Riding
end Defect
end PMix.Fixed
