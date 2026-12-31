module

public import PCoeff.FordSkip
public import PCoeff.GlenDifferent

/-! # Extract a first arrival from a word with no earlier destination -/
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


namespace Ford
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}

open Glen
variable {D : Set ℝ} {m₂ : ℕ}


theorem first_of (h : Walk p M₀ r₀) (hp : p.Valid) (hw : Widths M₀ x a₀)
    (hf : follows r₀ a₀ U a b) (hi : i ∉ U) (hl : l ∈ unfoldPath M₀ U)
    (hb : b ∈ piece r₀.top a₀ i) :
    ∃ v V, First p x (piece r₀.top a₀ i) l V v b := by
  obtain ⟨B,C,he,hC⟩ := final_occurrence hl
  have hh := Edge.lift h hp hw hf
  rw [he] at hh
  obtain ⟨w,hB,hw'⟩ := Traverse.cut_word hh
  refine ⟨w-L p x l,C,?_⟩
  rw [First,add_sub_cancel]
  refine ⟨hC,hw',hb,?_⟩
  intro m hm
  have h₀ : m+1+B.length < (unfoldPath M₀ U).length := by
    rw [he,List.length_append,List.length_cons]
    omega
  have h₁ := skip h hp hw hf hi h₀
  rwa [Function.iterate_add_apply,Edge.ending hB] at h₁

end Ford
end Riding
end Defect
end PMix.Fixed
