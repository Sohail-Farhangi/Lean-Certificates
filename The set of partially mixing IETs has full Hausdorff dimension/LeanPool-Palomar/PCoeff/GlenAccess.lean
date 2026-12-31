module

public import PCoeff.GlenThrough
public import PCoeff.EdgeRead

/-! # Carrying a last-departure witness forward -/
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


namespace Glen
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


def Access (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (G : Set ℝ) (b : ℝ) :=
  ∃ a ∉ G, ∃ U : List (Fin k), l ∉ U ∧ follows p x (l::U) (L p x l+a) b

theorem Access.extend (ha : Access p x l G a) (h : follows p x U a b) (hl : l ∉ U) :
    Access p x l G b := by
  obtain ⟨c,hc,V,hV,hf⟩ := ha
  exact ⟨_,hc,V++U,fun he ↦ (List.mem_append.mp he).elim hV hl,Edge.follow_add hf h⟩

theorem Access.step (ha : Access p x l G a)
    (hp : p.Valid) (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    (hi : l ∉ itinerary M₀ i) (hv : a ∈ piece r₀.top a₀ i) :
    Access p x l G (r₀.iet a₀ a) :=
  ha.extend (read_letter h hp hw hv) hi

end Glen
end Riding
end Defect
end PMix.Fixed
