module

public import PCoeff.PortsLeg

/-! # Adding the single-step row changes over a whole word -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}


def flips (z : Fin k → ℝ) (r : ℝ) : List (Fin k) → (Fin k → ℝ)
  | [] => 0
  | i::U => mark r i - mark (r-z i) i + flips z (r-z i) U

theorem ledger (hp : p.Valid) (ho : Terminal p.bottom o) (h : Sail p z i r U j) :
    ∃ c : ℝ, 0 ≤ c ∧
      left p i + vector U - left p j =
        height p (flips z r U + c • point o + mark (r-spanLen U z) j - mark r i) := by
  induction h with
  | stay i r =>
    refine ⟨0,le_rfl,?_⟩
    have he : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,Rauzy.visits]
    simp [he,flips,spanLen,nil]
  | @step i j n r U hn _ ih =>
    obtain ⟨c,hc,hs⟩ := leg hp ho hn
    obtain ⟨b,hb,ht⟩ := ih
    refine ⟨c+b,add_nonneg hc hb,?_⟩
    have hv : vector (i::U) = point i + vector U := (cons_vector i U).trans (congrArg (· + vector U) (Traverse.Region.vector_one i))
    have hz : r - spanLen (i::U) z = r-z i-spanLen U z := by simp [spanLen,sub_sub]
    rw [hv,flips,hz,add_smul]
    rw [show left p i + (point i+vector U) - left p n =
      (left p i + point i - left p j) + (left p j + vector U - left p n) by abel,hs,ht,← plus]
    congr 1
    abel

end Ports

end Riding

end Defect

end PMix.Fixed
