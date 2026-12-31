module

public import PCoeff.AltoContains

/-! # Zero coefficient of a coordinate bounded on a whole positive ray -/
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


theorem flat (hf : ∀ a : ℝ, 0 ≤ a → (x + Pi.single j a) ⬝ᵥ f ∈ Ico (0:ℝ) b) :
    f j = 0 := by
  have h (a : ℝ) (ha : 0 ≤ a) : x ⬝ᵥ f + a * f j ∈ Ico (0:ℝ) b := by
    simpa only [add_dotProduct,single_dotProduct] using hf a ha
  have h₀ : x ⬝ᵥ f ∈ Ico 0 b := by simpa using h 0 le_rfl
  have hb := h₀.1.trans_lt h₀.2
  rcases lt_trichotomy (f j) 0 with hl|hl|hl
  · have hh := (h (b/(-f j)) (div_nonneg hb.le (neg_nonneg.mpr hl.le))).1
    rw [div_neg,neg_mul,div_mul_cancel₀ _ hl.ne] at hh
    linarith only [hh,h₀.2]
  · exact hl
  have hh := (h (b/f j) (div_nonneg hb.le hl.le)).2
  rw [div_mul_cancel₀ _ hl.ne'] at hh
  linarith only [hh,h₀.1]

theorem absent (hl : l ∉ U) : vector U l = 0 := by
  have hm : Rauzy.visits U l = 0 := by
    induction U with
    | nil => rfl
    | cons i U ih =>
      simp only [List.mem_cons,not_or] at hl
      rw [Rauzy.visits_cons,ite_eq_right (Ne.symm hl.1),ih hl.2,zero_add]
  simp [vector,hm]

theorem same (h : Walk p J r₀) (hw : Widths J x a₀) (hl : l ∉ itinerary J j)
    (a : ℝ) : (product ℝ J *ᵥ (a₀ + Pi.single j a)) l = x l := by
  have hz := absent hl
  rw [Edge.transported,vector_one,mulVec_single_one] at hz
  rw [mulVec_add,← (h.width_iff.mp hw).2,Pi.add_apply,mulVec_single,Pi.smul_apply,hz,smul_zero,add_zero]

end Ferry
end Riding
end Defect
end PMix.Fixed
