module

public import PCoeff.DellAlong

/-! # Opposite shifts force a lower bound on the total number of suffix visits -/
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


def diameter (G : Set ℝ) (a s : ℝ) := |lengthTo G (a+s)-lengthTo G (a+-s)|

theorem Sieve.bill (h : Sieve p x l I G S) (Z : Floor W p x z d P) (hx : Independent x)
    (ha : Responsive W P x s t a) (hb : Responsive W P x s t b)
    (he : (p.iet x)^[n₀] a = b)
    (h₁ : 7*|s| ≤ 4*diameter G a s) (h₂ : 2*diameter G b s ≤ 3*|s|) :
    |s| ≤ 16*(visits (p.iet x) (Dell.rim p x l) n₀ a*flux I G) := by
  have h₃ := abs_le.mp (h.along Z hx ha.1 ha.2.1 hb.2.1 he)
  have h₄ := abs_le.mp (h.along Z hx ha.1 ha.2.2 hb.2.2 he)
  have h₅ := abs_sub_abs_le_abs_sub (lengthTo G (a+s)-lengthTo G (a+-s))
    (lengthTo G (b+s)-lengthTo G (b+-s))
  unfold diameter at h₁ h₂
  apply le_trans (b:=4*|(lengthTo G (a+s)-lengthTo G (a+-s))-
    (lengthTo G (b+s)-lengthTo G (b+-s))|)
  · linarith only [h₁,h₂,h₅]
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 4),abs_le]
  constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2]

end Dell
end Riding
end Defect
end PMix.Fixed
