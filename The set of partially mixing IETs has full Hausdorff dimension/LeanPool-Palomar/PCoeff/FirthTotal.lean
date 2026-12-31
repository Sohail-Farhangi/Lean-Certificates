module

public import PCoeff.FirthPosition
public import PCoeff.FirthCarry

/-! # Conservation of the total restricted length -/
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

theorem span_aux (hS : MeasurableSet S) (hx : ∀ m, 0 < x m) (hn : L₀.Nodup)
    (ha : 0 ≤ a) (hw : ∀ m ∈ L₀, f m = share S
      (Ico (a+position L₀ x m) (a+position L₀ x m+x m))) :
    lengthTo S (a + spanLen L₀ x) = lengthTo S a + spanLen L₀ f := by
  induction L₀ generalizing a with
  | nil => simp [spanLen]
  | cons j U ih =>
    have hj := hw j (by simp)
    simp only [position,ite_true,add_zero] at hj
    have ht : ∀ m ∈ U, f m = share S
        (Ico (a+x j+position U x m) (a+x j+position U x m+x m)) := by
      intro m hm
      have hm' : m ≠ j := fun h ↦ (List.nodup_cons.mp hn).1 (h ▸ hm)
      simpa only [position,ite_eq_right hm',← add_assoc] using hw m (by simp [hm])
    rw [show spanLen (j::U) x = x j + spanLen U x by simp [spanLen],
      show spanLen (j::U) f = f j + spanLen U f by simp [spanLen],← add_assoc,
      ih (List.nodup_cons.mp hn).2 (add_nonneg ha (hx j).le) ht,
      interval hS ha (le_add_of_nonneg_right (hx j).le),hj,add_assoc]

theorem total (hS : MeasurableSet S) (hx : ∀ m, 0 < x m) (hn : L₀.Nodup)
    (hl : ∀ i, i ∈ L₀) (hw : ∀ m, f m = share S (piece L₀ x m)) :
    lengthTo S (∑ i, x i) = ∑ i, f i := by
  have hh := span_aux (L₀:=L₀) (x:=x) (f:=f) hS hx hn (a:=0) le_rfl
    (fun m _ ↦ by simpa [piece] using hw m)
  rw [spanLen_full hn hl,spanLen_full hn hl] at hh
  simpa [lengthTo,share] using hh

theorem Carried.total_eq (h : Carried p x G S) (hp : p.Valid) (hx : ∀ m, 0 < x m)
    (hG : MeasurableSet G) (hS : MeasurableSet S) :
    lengthTo G (∑ i, x i) = lengthTo S (∑ i, x i) :=
  (total (f:=sizes p x G) hG hx hp.1 (fun i ↦ (hp.2.2 i).1) (fun _ ↦ rfl)).trans
    (total hS hx hp.2.1 (fun i ↦ (hp.2.2 i).2) h.full).symm

end Firth
end Riding
end Defect
end PMix.Fixed
