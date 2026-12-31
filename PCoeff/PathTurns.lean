module

public import PCoeff.PathCrossing

/-! # Pure turns have no entry cost -/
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


namespace PathCost
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


theorem turns (Z : Floor W p x z d P) (l : Fin k) (β : Bool) (n : ℕ) :
    Count x l β l l (n*p.jump x l) 0 := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact Count.zero
  | succ n ih =>
    have hh : Mute x l (p.jump x l) := by
      have hp := Z.valid
      refine ⟨vector (prior l p.bottom)-vector (prior l p.top),
        (vector_grid _).sub (vector_grid _),?_,?_⟩
      · rw [Pi.sub_apply,Barrier.prior_check hp.2.1 (fun j ↦ (hp.2.2 j).2) Z.widths,
          Barrier.prior_check hp.1 (fun j ↦ (hp.2.2 j).1) Z.widths]
        simp
      rw [dotProduct_sub,prior_span,prior_span,Rows.jump]
    rw [Nat.cast_succ,add_mul,one_mul]
    simpa only [zero_add] using ih.join (mute hh (β:=β) rfl)

end PathCost
end Riding
end Defect
end PMix.Fixed
