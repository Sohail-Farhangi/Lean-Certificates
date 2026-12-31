module

public import PCoeff.GlenMargin

/-! # Realizing the full width of an itinerary prefix -/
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


namespace Glen
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}


theorem ribbon (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀) (hi : itinerary M₀ i = U ++ j::V) :
    ∃ c : ℝ, Ico c (c+a₀ i) ⊆ Ico 0 (x j) ∧
      ∀ v ∈ Ico c (c+a₀ i), ∃ a, follows p x U a (L p x j+v) := by
  let c := L r₀ a₀ i + p.jump x ⬝ᵥ vector U - L p x j
  have hh : ∀ v ∈ Ico c (c+a₀ i), v ∈ Ico 0 (x j) ∧
      ∃ a, follows p x U a (L p x j+v) := by
    intro v hv
    have hv' : room (a₀ i) 0 (v-c) :=
      ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
    obtain ⟨w,hw',hh⟩ := margin hp hx h hw hi le_rfl hv'
    have he := Edge.endpoint hp hx hw'
    have h₀ : w = v := by unfold c at he; linarith only [he]
    subst w
    exact ⟨hh.mem le_rfl,_,hw'⟩
  exact ⟨c,fun _ hv ↦ (hh _ hv).1,fun _ hv ↦ (hh _ hv).2⟩

end Glen
end Riding
end Defect
end PMix.Fixed
