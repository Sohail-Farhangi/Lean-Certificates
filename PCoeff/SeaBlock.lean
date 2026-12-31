module

public import PCoeff.SeaEdge
public import PCoeff.SeaLast
public import PCoeff.PrismSimple

/-! # Two rows of a simple permutation cannot share an edge -/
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


theorem apart (hs : Simple p) (ha : After p.top i j) (hb : After p.bottom i j) : False := by
  have he : i = j := by
    apply hs
    intro v
    rw [height_eq,height_eq,Suspend.up,Suspend.up,dn,dn,ha v,hb v]
    ring
  have hv := ha (1:Fin k → ℝ)
  rw [he,Pi.one_apply] at hv
  linarith

theorem block (hs : Simple p) (ha : After p.top i j) (hb : 0 ≤ r - z i) :
    ¬ admits p z i j [i] r := by
  rintro ⟨U,hU,he⟩
  have hu : U = [i] := by simpa using perm_of he
  subst U
  cases hU with
  | step hn hh =>
    cases hh
    exact apart hs ha (hn.resolve_right (fun h ↦ h.1.not_ge hb)).2

end Sea
end Riding
end Defect
end PMix.Fixed
