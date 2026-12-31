module

public import PCoeff.PatrolCentral

/-! # Shifting hits into the inner part of a column -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter


def core (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (l : Fin k) (e : ℝ) : Set X :=
  inside P p x z l {u | room (x l) e u}

theorem centered (Z : Floor W p x z d P) (he : 0 < e) (hg : 0 < |p.jump x l|)
    (hh : |p.jump x l| ≤ e) (hb : 8*e ≤ x l) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ q ∈ inside P p x z l (Ico 0 (x l)),
      W.V.move b q ∈ core P p x z l e ∨ W.V.move (-b) q ∈ core P p x z l e := by
  obtain ⟨n,hn⟩ := central he hg hh hb
  refine ⟨n*height p z l,mul_nonneg (Nat.cast_nonneg n) (Z.high l).le,?_⟩
  rintro _ ⟨u,hu,y,hy,rfl⟩
  rcases hn u hu with h|h
  · exact .inl ⟨_,h,_,hy,Wake.roll Z hu (h.mem he.le) y⟩
  refine .inr ⟨_,h,_,hy,?_⟩
  simpa using signed_roll Z (n:=-(n:ℤ)) hu (by simpa using h.mem he.le) y

end Patrol
end Riding
end Defect
end PMix.Fixed
