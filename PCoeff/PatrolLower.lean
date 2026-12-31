module

public import PCoeff.PatrolRecord
public import PCoeff.MeterMagnitude

/-! # Lower sampling bound at every successful point -/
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


theorem lower (Z : Floor W p x z d P) (hd : 0 < d) (hx : Independent x)
    (hf : Grid f) (hs : x ⬝ᵥ f = s) (hl : |s| ≤ x l)
    (hg : 4*|p.jump x l| ≤ x l) (hp : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i)) (hτ : 0 ≤ τ)
    (hT : 2*(τ*|p.jump x l|) ≤ x l*height p z l) (ht : N*τ = t)
    (he : P (L p x i+u) y ∉ miss W s t) :
    |f l| ≤ ticks W (inside P p x z l (Ico 0 (x l))) τ (P (L p x i+u) y) N + 2 := by
  subst t
  obtain ⟨j,v,b,c,hv,hb,he',hc,h₀⟩ := record Z hg hp hu hy hτ hT N
  have hh := Meter.uniform Z hd hx hu hv hy hb he' he hl hf hs hc
  obtain ⟨c',ha,h₁,_⟩ := PathCost.count Z (by linarith only [hg,Z.widths l]) hp
    hu hy hv hb (mul_nonneg (Nat.cast_nonneg _) hτ) he'
  rw [Count.unique hx h₁ hc] at ha
  rw [abs_le] at hh ⊢
  cases β <;> simp only [Keel.sign,ite_true,Bool.false_eq_true,ite_false] at hh <;> constructor <;>
    linarith only [hh.1,hh.2,ha,h₀]

end Patrol
end Riding
end Defect
end PMix.Fixed
