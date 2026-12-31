module

public import PCoeff.GustRelative
public import PCoeff.PatrolLaunch

/-! # Surviving the vertical comparison after subtraction of whole turns -/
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


namespace Chime
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}

open Gust Meter
variable {s₂ t₂ t₁ : ℝ} {j₁ : ℤ}


def Echo (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (s t u : ℝ) :=
  W.V.move t (P (L p x i+u) 0) = P (L p x i+(u+s)) 0

theorem echo (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i)) (hs : u+s ∈ Ico 0 (x i))
    (hc : P (L p x i+u) 0 ∉ miss W s t) : Echo W P p x i s t u := by
  unfold Echo
  rw [← show W.H.move s (P (L p x i+u) 0) = W.V.move t _ from not_not.mp hc]
  exact Z.along i u s 0 hu hs ⟨le_rfl,Z.pos _⟩

theorem Echo.adjust (h : Echo W P p x i s t u) (Z : Floor W p x z d P)
    (hs : u+s ∈ Ico 0 (x i)) (he : s₂ = s+(j₁:ℝ)*p.jump x i)
    (hv : u+s₂ ∈ Ico 0 (x i)) :
    Echo W P p x i s₂ (t+j₁*height p z i) u := by
  unfold Echo at h ⊢
  rw [W.V.add,h]
  rw [he,← add_assoc u s] at hv ⊢
  exact signed_roll Z hs hv 0

end Chime
end Riding
end Defect
end PMix.Fixed
