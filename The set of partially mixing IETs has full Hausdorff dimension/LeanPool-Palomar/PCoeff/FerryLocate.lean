module

public import PCoeff.FerryAnchor

/-! # Evaluating the offset at arbitrary positive widths -/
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


namespace Ferry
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

open Glen


theorem locate (h : Walk p J r₀) (hp : p.Valid) (hw : Widths J x a₀)
    (he : itinerary J i = B++l::C) (hv : v ∈ Ico 0 (a₀ i)) :
    follows p x B (L r₀ a₀ i+v) (L p x l+(v+a₀ ⬝ᵥ anchor p r₀ J l i B)) ∧
      v+a₀ ⬝ᵥ anchor p r₀ J l i B ∈ Ico 0 (x l) := by
  have h₁ := read_letter h hp hw (cell_piece hv)
  rw [he] at h₁
  obtain ⟨b,hB,hC⟩ := Traverse.cut_word h₁
  have hb : b = L p x l+(v+a₀ ⬝ᵥ anchor p r₀ J l i B) := by
    rw [Edge.endpoint hp hw.positive hB,anchor,dotProduct_sub,prior_span,
      dotProduct_comm a₀,← Matrix.dotProduct_mulVec,← (h.width_iff.mp hw).2,
      sub_dotProduct,dotProduct_comm _ x,prior_span,Arc.dual hp]
    unfold L
    ring
  rw [hb] at hB hC
  rw [follows] at hC
  have hh : L p x l+(v+a₀ ⬝ᵥ anchor p r₀ J l i B) ∈ Ico (L p x l) (L p x l+x l) := hC.1
  exact ⟨hB,by linarith only [hh.1],by linarith only [hh.2]⟩

end Ferry
end Riding
end Defect
end PMix.Fixed
