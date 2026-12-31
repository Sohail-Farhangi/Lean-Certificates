module

public import PCoeff.SeaWidth
public import PCoeff.CordShallow

/-! # Uniqueness of an incident edge and the first obstruction -/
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


theorem same_next (hp : p.Valid) (ha : After p.top i j) (hb : After p.top i l) : j = l := by
  have hx : ∀ i : Fin k, 0 < (1 : Fin k → ℝ) i := fun _ ↦ zero_lt_one
  have hv : position p.top 1 j = position p.top 1 l := (ha 1).trans (hb 1).symm
  exact piece_unique hx (i:=j) (j:=l) (a:=p.top) (t:=position p.top 1 j)
    ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩
    ⟨hv.ge,hv.trans_lt (lt_add_of_pos_right _ (hx _))⟩ (hp.2.2 j).1 (hp.2.2 l).1

theorem same_prev (hp : p.Valid) (ha : After p.top i j) (hb : After p.top l j) : i = l := by
  have hx : ∀ i : Fin k, 0 < (1 : Fin k → ℝ) i := fun _ ↦ zero_lt_one
  have hv : position p.top 1 i = position p.top 1 l :=
    add_right_cancel ((ha 1).symm.trans (hb 1) :
      position p.top 1 i + (1:ℝ) = position p.top 1 l + (1:ℝ))
  exact piece_unique hx (i:=i) (j:=l) (a:=p.top) (t:=position p.top 1 i)
    ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩
    ⟨hv.ge,hv.trans_lt (lt_add_of_pos_right _ (hx _))⟩ (hp.2.2 i).1 (hp.2.2 l).1

end Sea
end Riding
end Defect
end PMix.Fixed
