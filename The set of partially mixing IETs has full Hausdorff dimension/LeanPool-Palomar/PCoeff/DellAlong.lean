module

public import PCoeff.DellCompare
public import PCoeff.DellRise

/-! # Applying both shifts to a path with equal displacements -/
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


namespace Dell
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

open Ria Fjord

open Weir
variable {ε : ℝ}


def Response (W : Axes μ) (P : ℝ → ℝ → X) (x : Fin k → ℝ) (s t a : ℝ) :=
  a+s ∈ PMix.Rauzy.base x ∧ W.V.move t (P a 0) = P (a+s) 0

def Responsive (W : Axes μ) (P : ℝ → ℝ → X) (x : Fin k → ℝ) (s t a : ℝ) :=
  a ∈ PMix.Rauzy.base x ∧ Response W P x s t a ∧ Response W P x (-s) (-t) a

theorem Sieve.along (h : Sieve p x l I G S) (Z : Floor W p x z d P) (hx : Independent x)
    (ha : a ∈ PMix.Rauzy.base x) (ha' : Response W P x s t a)
    (hb : Response W P x s t b) (he : (p.iet x)^[n₀] a = b) :
    |(lengthTo G (a+s)-lengthTo G a)-(lengthTo G (b+s)-lengthTo G b)| ≤
      2*(visits (p.iet x) (Dell.rim p x l) n₀ a*flux I G) := by
  obtain ⟨r,hr,he'⟩ := rise Z ha n₀
  have hh : W.V.move r (P (a+s) 0) = P (b+s) 0 := by
    rw [← ha'.2,← hb.2,← W.V.add,add_comm,W.V.add,he',he]
  obtain ⟨m,hm⟩ := drop Z ha'.1 hb.1 hr hh
  exact h.compare hx ha ha'.1 he hm

end Dell
end Riding
end Defect
end PMix.Fixed
