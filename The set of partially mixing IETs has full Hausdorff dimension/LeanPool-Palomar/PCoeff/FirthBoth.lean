module

public import PCoeff.FirthCommon

/-! # Both directions of the repeated comparison -/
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


theorem both (Z : Floor W p x z d P) (hg : 4*|p.jump x i| ≤ x i)
    (hs : 4*(N*|s|) ≤ x i) (hu : u ∈ lane p x i)
    (hc : u ∉ Gust.lanes W P p x i s t (x i/4) N) :
    ∀ e ∈ ({N*s,-(N*s)} : Set ℝ), ∃ r,
      (r = if e = N*s then N*t else -(N*t)) ∧
      u+e ∈ Ico 0 (x i) ∧ Echo W P p x i e r u := by
  intro e he
  by_cases h : e = N*s
  · subst e
    exact ⟨N*t,by simp,Ferry.echoes Z hg hs hu hc le_rfl⟩
  have he' : e = -(N*s) := (Set.mem_insert_iff.mp he).resolve_left h
  have hg' : u ∉ Gust.lanes W P p x i (-s) (-t) (x i/4) N := by
    simpa only [Gust.lanes,PathCost.faults,neg_neg,union_comm] using hc
  refine ⟨-(N*t),by rw [ite_eq_right h],?_⟩
  rw [he',← mul_neg,← mul_neg]
  exact Ferry.echoes Z hg (by rwa [abs_neg]) hu hg' le_rfl

end Firth
end Riding
end Defect
end PMix.Fixed
