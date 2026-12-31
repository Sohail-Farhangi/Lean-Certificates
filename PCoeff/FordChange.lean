module

public import PCoeff.FordBound
public import PCoeff.TilesMass

/-! # Locate each transition on a level of the later tower -/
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


def Change (M : List (Arrow (Fin k))) (l i : Fin k) (U : List (Fin k)) (n : ℕ) :=
  ∃ V B C, U = (V++B) ++ i::C ∧ n = (V++B).length ∧ i ∉ B ∧ l ∈ unfoldPath M B

open scoped Classical
def changes (M : List (Arrow (Fin k))) (l i : Fin k) (U : List (Fin k)) :=
  (Finset.range U.length).filter (Change M l i U)

theorem land_level {J : List (Arrow (Fin k))}
    (h : Walk p M₀ r₀) (hp : p.Valid) (hw : Widths M₀ x a₀)
    (hn : Change J l i (itinerary M₀ j) N) :
    level p r₀ x a₀ j N ⊆ (· + -L p x i) ⁻¹' Passage J l i p x := by
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨V,B,C,he,rfl,hi,hl⟩ := hn
  have h₀ := read_letter h hp hw ha
  rw [he] at h₀
  obtain ⟨b,hb,hc⟩ := Traverse.cut_word h₀
  obtain ⟨c,_,hd⟩ := Traverse.cut_word hb
  rw [follows] at hc
  rw [mem_preimage,ending hb]
  refine ⟨?_,B,c,hi,hl,?_⟩
  · have hc : b ∈ Ico (L p x i) (L p x i + x i) := hc.1
    exact ⟨by linarith only [hc.1],by linarith only [hc.2]⟩
  rwa [show L p x i + (b + -L p x i) = b by ring]

end Ford
end Riding
end Defect
end PMix.Fixed
