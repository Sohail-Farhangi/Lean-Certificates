module

public import PCoeff.PathTurns
public import PCoeff.PathBefore

/-! # Moving a free starting point back by whole turns -/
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


theorem Open.earlier (ho : Open W P p x z l β u y t)
    (Z : Floor W p x z d P) (hx : Independent x)
    (hg : |p.jump x l| ≤ x l) (hf : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x l)) (hy : y ∈ Ico 0 (height p z l))
    (ht : 0 ≤ t) (hw : w₁ ∈ Ico 0 (x l)) (he : w₁+N*p.jump x l = u) :
    Open W P p x z l β w₁ y t := by
  have h₀ : 0 ≤ (N:ℝ)*height p z l :=
    mul_nonneg (by positivity) (Z.high l).le
  have h' : Open W P p x z l β w₁ y (N*height p z l+t) := by
    obtain ⟨j,v,b,hv,hb,h₁,h₂⟩ := ho
    refine ⟨j,v,b,hv,hb,?_,?_⟩
    · rw [W.V.add,Wake.roll Z (N:=N) hw (by rwa [he]),he,h₁]
    rw [show v-w₁ = N*p.jump x l+(v-u) by linarith only [he]]
    simpa only [zero_add] using (turns Z l β N).join h₂
  exact h'.before Z hx hg hf hw hy ⟨ht,le_add_of_nonneg_left h₀⟩

end PathCost
end Riding
end Defect
end PMix.Fixed
