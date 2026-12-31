module

public import PCoeff.FjordFrom

/-! # Turning a marked interval boundary into a finite code -/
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


def BarrierAt (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (l : Fin k) (β : Bool) (r₀ : Rows (Fin k)) (a₀ : Fin k → ℝ)
    (j : Fin k) (c : ℝ) (N : ℕ) (u v : ℝ) :=
  ∃ i : Option (Fin k × Fin (N+2)), ∃ w, From W P p x z l β
    (tag P p x r₀ a₀ j i) (fee c i) w ∧ w ∈ Ioc u v

theorem marked (Z : Floor W p x z d P) (hg : 4*|p.jump x l| ≤ x l)
    (hu : u ∈ lane p x l) (hv : v ∈ lane p x l)
    (hc : c ≤ N) (hm : Mark W P p x l β l 0 u v c) :
    BarrierAt W P p x z l β r₀ a₀ j c N u v := by
  obtain ⟨a,ha,o,m,hc',h₀,r,hr⟩ := hm
  have ha' : a ∈ lane p x l := ⟨hu.1.trans ha.1.le,ha.2.trans_lt hv.2⟩
  have hm' : m < N+2 := by
    have hh : (m:ℝ) < N+2 := by linarith only [hc,hc']
    exact_mod_cast hh
  exact ⟨some (o,⟨m,hm'⟩),a,⟨ha',⟨l,o,a,0,Ferry.base Z (situated hg ha'),
    Ferry.base Z ⟨le_rfl,Z.widths o⟩,h₀⟩,r,hr⟩,ha⟩

end Fjord
end Riding
end Defect
end PMix.Fixed
