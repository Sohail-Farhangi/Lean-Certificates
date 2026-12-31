module

public import PCoeff.StraitSetting
public import PCoeff.FerryBudget

/-! # The absolute set of successful starts on a strip -/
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

omit [IsFiniteMeasure μ]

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


def patch (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) (s t : ℝ) (N : ℕ) :=
  strip p x l \ ((· + -L p x l) ⁻¹' Gust.lanes W P p x l s t (x l/4) N)

omit [MeasurableEq X] in
theorem offset (ha : a ∈ patch W P p x l s t N) :
    ∃ u ∈ clear W P p x l s t N, a = L p x l+u := by
  refine ⟨a + -L p x l,⟨⟨?_,?_⟩,ha.2⟩,by ring⟩
  · linarith only [ha.1.1]
  linarith only [ha.1.2]

include hm in
theorem patch_meas (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (s t : ℝ) (N : ℕ) :
    MeasurableSet (patch W P p x l s t N) :=
  measurableSet_Ico.inter ((Gust.measurable_lanes hm ..).preimage (measurable_id.add_const _)).compl

include hm in
theorem patch_miss (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (s t : ℝ) (N : ℕ) :
    volume.real (strip p x l \ patch W P p x l s t N) ≤
      volume.real (Gust.lanes W P p x l s t (x l/4) N) := by
  let B := Gust.lanes W P p x l s t (x l/4) N
  have he : volume ((· + -L p x l) ⁻¹' B) = volume B := by
    rw [← Measure.map_apply (show Measurable (fun a : ℝ ↦ a + -L p x l) from measurable_id.add_const _) (show MeasurableSet B from Gust.measurable_lanes hm W p x l s t _ N),
      (measurePreserving_add_right volume (-L p x l)).map_eq]
  change _ ≤ volume.real B
  have he' : volume.real ((· + -L p x l) ⁻¹' B) = volume.real B := congrArg ENNReal.toReal he
  rw [← he']
  apply measureReal_mono _ (by rw [he]; exact Ferry.finite_lanes W P p x l s t _ N)
  intro a ha
  by_contra h
  exact ha.2 ⟨ha.1,h⟩

end Strait
end Riding
end Defect
end PMix.Fixed
