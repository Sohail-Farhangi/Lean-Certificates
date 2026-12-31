module

public import PCoeff.MeterSampled
public import PCoeff.PathTurns
public import PCoeff.WakeLand

/-! # Coordinates at an entrance from a different column -/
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


namespace Patrol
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


theorem fresh (Z : Floor W p x z d P) (hi : i ≠ l)
    (hu : u ∈ Ico 0 (x i)) (h : R p x i+u = L p x l+v) :
    v-p.jump x l ∉ Ico 0 (x l) := by
  intro h₀
  have ha : R p x i+u ∈ piece p.bottom x i :=
    ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩
  have hb : R p x i+u ∈ piece p.bottom x l := by
    rw [h,show L p x l+v = position p.bottom x l+(v-p.jump x l) by
      unfold L Rows.jump; ring]
    exact ⟨le_add_of_nonneg_right h₀.1,add_lt_add_right h₀.2 _⟩
  exact hi (piece_unique Z.widths ha hb (Z.valid.2.2 i).2 (Z.valid.2.2 l).2)

theorem stay (hv : v ∈ Ico 0 b) (h : v-g ∉ Ico 0 b)
    (ha : a ∈ Ico 0 b) (he : a = (n₀:ℝ)*|g|) (hb : a+|g| ≤ b) :
    v+n₀*g ∈ Ico 0 b := by
  rw [Set.mem_Ico,not_and_or] at h
  rcases h with h|h
  · have h₀ : 0 ≤ g := by linarith only [h,hv.1]
    rw [abs_of_nonneg h₀] at he hb
    constructor <;> linarith only [h,he,hb,hv.1,ha.1]
  have h₀ : g ≤ 0 := by linarith only [h,hv.2]
  rw [abs_of_nonpos h₀] at he hb
  constructor <;> linarith only [h,he,hb,hv.2,ha.1]

end Patrol
end Riding
end Defect
end PMix.Fixed
