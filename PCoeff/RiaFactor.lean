module

public import PCoeff.RiaUniform

/-! # Preserving the comparison through arbitrarily many steps -/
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


namespace Ria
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

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}

open Strait Alto Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}


theorem factor.step (h : factor x f c) (e : Arrow (Fin k)) :
    factor (e.matrix ℝ *ᵥ x) (e.matrix ℝ *ᵥ f) c := by
  rintro ⟨j,hj⟩ i
  have hh : ∃ j, x j ≤ 2*f j := by
    rcases eq_or_ne j e.winner with rfl|hj'
    · rw [e.mul_winner,e.mul_winner] at hj
      by_contra! hn
      linarith only [hj,hn e.winner,hn e.loser]
    rw [e.mul_other _ hj',e.mul_other _ hj'] at hj
    exact ⟨j,hj⟩
  rcases eq_or_ne i e.winner with rfl|hi
  · rw [e.mul_winner,e.mul_winner,mul_add]
    exact add_le_add (h hh _) (h hh _)
  rw [e.mul_other _ hi,e.mul_other _ hi]
  exact h hh i

theorem factor.along (h : factor x f c) (J : List (Arrow (Fin k))) :
    factor (product ℝ J *ᵥ x) (product ℝ J *ᵥ f) c := by
  induction J with
  | nil => simpa [product] using h
  | cons e J ih =>
    simpa only [product,List.map_cons,List.prod_cons,mulVec_mulVec] using ih.step e

theorem factors (h : Walk p J r₀) (hp : p.Valid) (hw : Widths J x a₀)
    (hG : MeasurableSet G) (hc : Carried p x G G) (h' : Walk r₀ M₃ r₁)
    (hw' : Widths M₃ a₀ b₀) (hu : uniform (product ℝ M₃) b) :
    factor x (sizes p x G) (2*b*b) := by
  rw [transfer h hp hw hG hc,(h.width_iff.mp hw).2]
  apply factor.along
  rw [transfer h' (h.valid hp) hw' hG (carry h hp hw hc),(h'.width_iff.mp hw').2]
  exact hu.factor (fun i ↦ ((h'.width_iff.mp hw').1 i).le) (fun _ ↦ measureReal_nonneg)

end Ria
end Riding
end Defect
end PMix.Fixed
