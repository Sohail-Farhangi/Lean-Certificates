module

public import PCoeff.FerryUntouched
public import PCoeff.StrandPole

/-! # Orthogonality of the two turns in both charts -/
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


theorem orthogonal (h : Walk p J r₀) (hp : p.Valid) (hw : Widths J x a₀)
    (hf : Traverse.Bank.facing p l U) (hg : |p.jump x l| < a₀ j) :
    Mute a₀ j (p.jump x l) ∧ Mute x l (r₀.jump a₀ j) := by
  have hz := untouched h hp hw hf hg
  constructor
  · let f := vector (prior l p.bottom)-vector (prior l p.top)
    refine ⟨f ᵥ* product ℝ J,along_grid ((vector_grid _).sub (vector_grid _)) J,?_,?_⟩
    · have hh : vector (itinerary J j) ⬝ᵥ f = 0 := by
        unfold f
        rw [dotProduct_sub,prior_span,prior_span]
        exact hz
      rw [Edge.transported,vector_one,mulVec_single_one,dotProduct_comm] at hh
      exact hh
    rw [dotProduct_comm,← Matrix.dotProduct_mulVec,← (h.width_iff.mp hw).2,
      dotProduct_comm]
    unfold f
    rw [dotProduct_sub,prior_span,prior_span,Rows.jump]
  refine ⟨_,grid_height p (vector_grid (itinerary J j)),?_,?_⟩
  · rw [height_jump,Pi.neg_apply,hz,neg_zero]
  rw [dotProduct_comm,← Arc.dual hp,Edge.transported,vector_one]
  exact pole_jump h hp hw j

end Ferry
end Riding
end Defect
end PMix.Fixed
