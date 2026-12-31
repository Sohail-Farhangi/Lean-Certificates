module

public import PCoeff.KeelTally

/-! # Vanishing intersection with a return column forces a power, without a terminal assumption -/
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


namespace Keel
variable {l : Fin k} {N : ℕ}

open Prism.Shape Traverse.Region
variable {β : Bool} {A₀ B₀ w₀ : ℝ}


theorem forced_power (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : a ∈ piece p.top x l) (hb : b ∈ piece p.top x l)
    (h : Match p x f a b) :
    Grid (height p f) ∧ (height p f l = 0 → multiple p f l) := by
  obtain ⟨V,hn,hv,he⟩ := h
  change row p (vector V-f) = 0 at he
  rw [map_sub,sub_eq_zero] at he
  refine ⟨?_,fun hl ↦ ?_⟩
  · change Grid (row p f)
    rw [← he]
    exact grid_height p (vector_grid V)
  obtain ⟨β,hβ⟩ : ∃ β, Facing β (L p x l) (R p x l) := by
    rcases le_total (L p x l) (R p x l) with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  have hg : height p (vector V) l = 0 := (congrFun he l).trans hl
  have hh := (tally hp hx hβ hv).2 (by
    rw [hg,mul_zero,zero_add,mark_zero β (A₀:=L p x l) (w₀:=x l) ha,
      mark_zero β (A₀:=L p x l) (w₀:=x l) hb]) ha
  refine ⟨V.length,List.length_pos_iff.mpr hn,?_⟩
  rw [hh,map_smul] at he
  exact he.symm

end Keel
end Riding
end Defect
end PMix.Fixed
