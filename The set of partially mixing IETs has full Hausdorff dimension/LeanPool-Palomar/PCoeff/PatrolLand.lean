module

public import PCoeff.PatrolFresh

/-! # Fresh arrivals remain in the tower for half a circulation -/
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


theorem landing (Z : Floor W p x z d P)
    (hu : u ∈ Ico 0 (x l)) (h : u-p.jump x l ∉ Ico 0 (x l)) (ht : 0 ≤ t)
    (hg : 4*|p.jump x l| ≤ x l)
    (hb : 2*(t*|p.jump x l|) ≤ x l*height p z l) (β : Bool) :
    ∃ v y, v ∈ Ico 0 (x l) ∧ y ∈ Ico 0 (height p z l) ∧
      W.V.move t (P (L p x l+u) 0) = P (L p x l+v) y ∧ Count x l β l l (v-u) 0 := by
  let n := ⌊t/height p z l⌋₊
  have hh := Z.high l
  have h₀ : n*height p z l ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))
  have h₁ : t < (n+1:ℝ)*height p z l := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have h₂ : 2*(n*|p.jump x l|) ≤ x l := by
    apply le_of_mul_le_mul_right _ hh
    linarith only [hb,mul_le_mul_of_nonneg_right h₀ (abs_nonneg (p.jump x l))]
  have hv := stay hu h (n₀:=n) (a:=n*|p.jump x l|) ⟨mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _),
    by linarith only [h₂,Z.widths l]⟩ rfl (by linarith only [h₂,hg,Z.widths l])
  refine ⟨_,t-n*height p z l,hv,⟨sub_nonneg.mpr h₀,by linarith only [h₁]⟩,?_,?_⟩
  · simpa using Wake.land Z (n:=n) hu (by simpa using hv) 0 t
  rw [add_sub_cancel_left]
  exact PathCost.turns Z l β n

end Patrol
end Riding
end Defect
end PMix.Fixed
