module

public import PCoeff.AltoActive
public import PCoeff.FordCount
public import PCoeff.GlenTransfer

/-! # Determining the earlier label from the phase on a later floor -/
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


namespace Alto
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


theorem contains (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (hl : q ∈ inside P p x z l (Ico 0 (x l)))
    (hi : q ∈ inside P r₀ a₀ (undo J z) i (Ico 0 (a₀ i))) :
    l ∈ itinerary J i := by
  obtain ⟨u,hu,b,hb,rfl⟩ := hl
  obtain ⟨v,hv,y,hy,he⟩ := hi
  rw [← Traverse.cost_label h Z.valid z i] at hy
  obtain ⟨B,j,C,hc,hb'⟩ := Glen.phase _ hy
  obtain ⟨w,hw',hw''⟩ := Glen.margin Z.valid Z.widths h hw hc (e:=0) le_rfl
    (v:=v) ⟨hv.1,by rw [add_zero]; exact hv.2⟩
  have he' : P (L r₀ a₀ i+v) y = P (L p x j+w) (y - Edge.cost (height p z) B) := by
    rw [← Riding.climb Z hw',add_sub_cancel]
  obtain ⟨rfl,_,_⟩ := coords Z hu (hw''.mem le_rfl) hb hb' (he.trans he')
  rw [hc]
  exact List.mem_append.mpr (Or.inr List.mem_cons_self)

end Alto
end Riding
end Defect
end PMix.Fixed
