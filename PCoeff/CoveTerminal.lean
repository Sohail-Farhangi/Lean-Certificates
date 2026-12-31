module

public import PCoeff.CoveRight
public import PCoeff.CoveOrigins

/-! # The only possible exception at the right edge -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}

open RankBand.Tide.Back


structure Edges (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k) (τ : ℝ) : Prop where
  top : min (Suspend.up p z i) (Suspend.up p z j) ≤ τ
  bottom : min (dn p z i) (dn p z j) ≤ τ
  side : regular p z i → regular p z j → min (corner p z i) (corner p z j) ≤ τ

theorem Edges.swap (he : Edges p z i j τ) : Edges p z j i τ :=
  ⟨(min_comm _ _).trans_le he.top,(min_comm _ _).trans_le he.bottom,
    fun hj hi ↦ (min_comm _ _).trans_le (he.side hi hj)⟩

theorem Edges.terminal (he : Edges p z i j τ) (hp : p.Valid)
    (hc : z ∈ cone p) (h₀ : 0 ≤ ∑ m, z m) (hτ : 0 ≤ τ) (hz : Apart z τ)
    (hi : ¬ Terminal p.bottom i) : Terminal p.bottom j := by
  by_contra hj
  have hh := he.side (hz.inner hp hc h₀ hτ hi) (hz.inner hp hc h₀ hτ hj)
  exact hh.not_gt (lt_min (hz.right hp hc h₀ i) (hz.right hp hc h₀ j))

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
