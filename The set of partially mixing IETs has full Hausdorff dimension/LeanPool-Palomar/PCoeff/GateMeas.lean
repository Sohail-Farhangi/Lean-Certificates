module

public import PCoeff.GateRegular

/-! # Measurability of the separation tests -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Dusk
variable {D b₁ : ℝ}


theorem calm_meas (p : Rows (Fin k)) (D δ : ℝ) :
    MeasurableSet {x | Calm p D δ x} := by
  unfold Calm
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun σ ↦
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  exact (Hazard.Span.alarm_meas (φ:=diff r.val σ i j) p D δ).compl

theorem pin_meas (w : Fin k) (S : Finset (Fin k)) (δ b : ℝ) :
    MeasurableSet {x | Pinched x w S δ b} := by
  have he (x) : Pinched x w S δ b ↔ S.Nonempty ∧ w ∉ S ∧
      (∀ i ∈ S, x i ≤ b*x w) ∧ (∀ i ∉ S, k * (b*x w) ≤ δ * x i) :=
    ⟨fun h ↦ ⟨h.hit,h.out,h.small,h.apart⟩,fun h ↦ ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  simp only [he,ofPred_and,ofPred_forall]
  refine (MeasurableSet.const _).inter ((MeasurableSet.iInter fun _ ↦ MeasurableSet.const False).inter
    ((MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ ?_).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ ?_)))
  · exact measurableSet_le (measurable_pi_apply i) (measurable_const.mul (measurable_pi_apply w))
  exact measurableSet_le (measurable_const.mul (measurable_const.mul (measurable_pi_apply w)))
    (measurable_const.mul (measurable_pi_apply i))

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
