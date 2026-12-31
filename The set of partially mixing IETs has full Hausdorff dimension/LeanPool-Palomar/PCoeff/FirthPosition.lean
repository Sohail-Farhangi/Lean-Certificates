module

public import PCoeff.FjordBound
public import PCoeff.EdgeShare

/-! # Partial length coordinates on a row -/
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


namespace Firth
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

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}


def lengthTo (S : Set ℝ) (b : ℝ) := share S (Ico 0 b)

theorem interval (hS : MeasurableSet S) (ha : 0 ≤ a) (hab : a ≤ b) :
    lengthTo S b = lengthTo S a + share S (Ico a b) := by
  unfold lengthTo
  rw [← share_ico hS,Ico_union_Ico_eq_Ico ha hab]

theorem position_aux (hS : MeasurableSet S) (hx : ∀ m, 0 < x m) (hn : L₀.Nodup)
    (ha : 0 ≤ a) (hw : ∀ m ∈ L₀, f m = share S
      (Ico (a+position L₀ x m) (a+position L₀ x m+x m))) (i : Fin k) :
    lengthTo S (a + position L₀ x i) = lengthTo S a + position L₀ f i := by
  induction L₀ generalizing a with
  | nil => simp [position]
  | cons j U ih =>
    by_cases he : i = j
    · subst i; simp [position]
    have hj := hw j (by simp)
    simp only [position,ite_true,add_zero] at hj
    have ht : ∀ m ∈ U, f m = share S
        (Ico (a+x j+position U x m) (a+x j+position U x m+x m)) := by
      intro m hm
      have hm' : m ≠ j := fun h ↦ (List.nodup_cons.mp hn).1 (h ▸ hm)
      simpa only [position,ite_eq_right hm',← add_assoc] using hw m (by simp [hm])
    rw [position,ite_eq_right he,position,ite_eq_right he,← add_assoc,
      ih (List.nodup_cons.mp hn).2 (add_nonneg ha (hx j).le) ht,
      interval hS ha (le_add_of_nonneg_right (hx j).le),hj,add_assoc]

theorem position_eq (hS : MeasurableSet S) (hx : ∀ m, 0 < x m) (hn : L₀.Nodup)
    (hw : ∀ m, f m = share S (piece L₀ x m)) (i : Fin k) :
    lengthTo S (position L₀ x i) = position L₀ f i := by
  have hh := position_aux (L₀:=L₀) (x:=x) (f:=f) hS hx hn (a:=0) le_rfl
    (fun m _ ↦ by simpa [piece] using hw m) i
  simpa [lengthTo,share] using hh

end Firth
end Riding
end Defect
end PMix.Fixed
