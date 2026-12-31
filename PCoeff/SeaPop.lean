module

public import PCoeff.SeaEdge
public import PCoeff.SeaLast

/-! # A forced initial step may be deleted -/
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


theorem pop (hp : p.Valid) (ha : After p.top i j) (hs : r-z i < 0)
    (hr : admits p z i l (i::U) r) :
    admits p z j l U (r-z i) := by
  obtain ⟨V,hV,he⟩ := hr
  cases hV with
  | stay =>
    have hh := (perm_of he).length_eq
    simp at hh
  | @step i m j' r V hn h =>
    have hn' : After p.top i m := by
      rcases hn with hh|⟨_,hh|⟨hh,_⟩⟩
      · exact (hs.not_ge hh.1).elim
      · exact hh
      exact (no_next hp.1 (fun a ↦ (hp.2.2 a).1) hh ha).elim
    have hj := same_next hp hn' ha
    subst m
    rw [cons_vector i V,cons_vector i U] at he
    exact ⟨V,h,add_left_cancel he⟩

end Sea
end Riding
end Defect
end PMix.Fixed
