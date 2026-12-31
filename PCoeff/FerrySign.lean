module

public import PCoeff.FerryCombine

/-! # The target count controls the sign of a paired flight -/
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


namespace Ferry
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


theorem Ledger.positive (hc : Ledger P p x z l β q₁ q₂ c)
    (Z : Floor W p x z d P) (hx : Independent x)
    (hg : |p.jump x l| ≤ x l) (hd : Facing β (L p x l) (R p x l))
    (he : W.V.move t q₁ = q₂) (ha : 0 < c) : 0 < t := by
  by_contra! ht
  have hh : W.V.move (-t) q₂ = q₁ := by rw [← he,← W.V.add,add_neg_cancel,W.V.zero]
  exact (not_le_of_gt ha) (neg_nonneg.mp (hc.flip.nonneg Z hx hg hd (neg_nonneg.mpr ht) hh))

theorem Ledger.compare (hc : Ledger P p x z l β q₁ q₂ c)
    (hc' : Ledger P p x z l β q₁ q₃ c₁)
    (Z : Floor W p x z d P) (hx : Independent x)
    (hg : |p.jump x l| ≤ x l) (hd : Facing β (L p x l) (R p x l))
    (he : W.V.move t q₁ = q₂) (he' : W.V.move r q₁ = q₃) (ht : t ≤ r) : c ≤ c₁ := by
  have hh : W.V.move (r-t) q₂ = q₃ := by rw [← he,← W.V.add,add_sub_cancel,he']
  have h := (hc.flip.join Z hc').nonneg Z hx hg hd (sub_nonneg.mpr ht) hh
  linarith only [h]

end Ferry
end Riding
end Defect
end PMix.Fixed
