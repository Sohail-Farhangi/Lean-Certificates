module

public import PCoeff.FjordMark

/-! # Extending a common portion of the flight by one step -/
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


namespace Fjord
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


theorem Steady.before (hh : Steady W P p x n j 0 b t a w₁ w₂)
    (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x i))
    (he : R p x i+u = L p x n+a) (he' : R p x i+v = L p x n+w₁)
    (hr : height p z i-y+t = r) :
    Steady W P p x i j y b r u v w₂ := by
  intro ξ hξ
  have h : ξ ∈ Ico 0 (x i) := ⟨hu.1.trans hξ.1,hξ.2.trans_lt hv.2⟩
  have h' : R p x i+ξ = L p x n+(a+(ξ-u)) := by linarith only [he]
  rw [← hr,W.V.add,Wake.next Z h h' y,hh _ ⟨by linarith only [hξ.1],
    by linarith only [hξ.2,he,he']⟩,add_sub_cancel_left]

theorem Mark.before (hh : Mark W P p x l β n 0 a w₁ c)
    (Z : Floor W p x z d P) (hg : |p.jump x l| ≤ x l)
    (hf : Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x i)) (ha : a ∈ Ico 0 (x n))
    (he : R p x i+u = L p x n+a) (he' : R p x i+v = L p x n+w₁) (y : ℝ) :
    Mark W P p x l β i y u v (enter l i n+c) := by
  obtain ⟨ξ,hξ,j,m,hm,hc,r,hr⟩ := hh
  have h : u+(ξ-a) ∈ Ioc u v := ⟨by linarith only [hξ.1],by linarith only [hξ.2,he,he']⟩
  have h' : u+(ξ-a) ∈ Ico 0 (x i) := ⟨hu.1.trans h.1.le,h.2.trans_lt hv.2⟩
  have h₀ : R p x i+(u+(ξ-a)) = L p x n+ξ := by linarith only [he]
  obtain ⟨m',_,hm'⟩ := one l i n
  refine ⟨_,h,j,m'+m,?_,?_,height p z i-y+r,?_⟩
  · rw [Nat.cast_add,hm']
    linarith only [hm]
  · rw [Nat.cast_add,← hm',show 0-(u+(ξ-a)) = (a-u)+(0-ξ) by ring]
    exact (crossing Z.valid Z.widths hg hf hu ha he).join hc
  rw [W.V.add,Wake.next Z h' h₀ y,hr]

end Fjord
end Riding
end Defect
end PMix.Fixed
