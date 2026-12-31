module

public import PCoeff.PatrolClean

/-! # Choosing a clean link starting in a subset reached after a fixed shift of either sign -/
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



open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

variable {D E F₁ : Set X}


variable {B₁ : Set X}

theorem Plentiful.shift (h : Plentiful W A s t a K)
    (ha : MeasurableSet A) (hd : MeasurableSet D) (he : MeasurableSet E) (hf : MeasurableSet F₁)
    (hK : 0 ≤ K) (ha' : 0 ≤ a) (hb : 0 ≤ b)
    (hr : ∀ q ∈ A, W.V.move b q ∈ B₁ ∨ W.V.move (-b) q ∈ B₁)
    (hl : a*error W s t + 24*K*(2*μ.real E + μ.real F₁) < a*μ.real D) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ q ∈ B₁, q ∉ E ∧ W.V.move r q ∈ D ∧ W.V.move r q ∉ F₁ := by
  let U := (W.V.move b ⁻¹' E) ∪ (W.V.move (-b) ⁻¹' E)
  have hu : μ.real U ≤ 2*μ.real E := by
    refine (measureReal_union_le ..).trans_eq ?_
    rw [(W.ver b).measureReal_preimage he.nullMeasurableSet,
      (W.ver (-b)).measureReal_preimage he.nullMeasurableSet,two_mul]
  have hl' : a*error W s t + 24*K*(μ.real U + μ.real (W.V.move b ⁻¹' F₁)) <
      a*μ.real (W.V.move b ⁻¹' D) := by
    rw [(W.ver b).measureReal_preimage hf.nullMeasurableSet,
      (W.ver b).measureReal_preimage hd.nullMeasurableSet]
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add hu le_rfl) (by positivity))) hl
  obtain ⟨r,ht,q,hq,h₁,h₂,h₃⟩ := h.clean ha (hd.preimage (W.ver b).measurable)
    (hf.preimage (W.ver b).measurable) hK ha' hl'
  have h₄ : W.V.move (r+b) q ∈ D ∧ W.V.move (r+b) q ∉ F₁ := by
    rw [W.V.add]
    exact ⟨h₂,h₃⟩
  rcases hr q hq with hh|hh
  · refine ⟨r,ht.1,_,hh,fun hu ↦ h₁ (Or.inl hu),?_⟩
    rw [← W.V.add,add_comm b r]
    exact h₄
  refine ⟨r+b+b,add_nonneg (add_nonneg ht.1 hb) hb,_,hh,fun hu ↦ h₁ (Or.inr hu),?_⟩
  rw [← W.V.add,show -b+(r+b+b) = r+b by ring]
  exact h₄

end Patrol
end Riding
end Defect
end PMix.Fixed
