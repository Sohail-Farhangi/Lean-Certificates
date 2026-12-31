module

public import PCoeff.FordBound
public import PCoeff.TilesMass
public import PCoeff.TraverseWide

/-! # Measuring levels without normalizing the induced base -/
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


theorem weight (h : Walk p M₀ r₀) (hp : p.Valid) (hw : Widths M₀ x a₀)
    (hn : N < (itinerary M₀ i).length) :
    MeasurableSet (level p r₀ x a₀ i N) ∧ volume.real (level p r₀ x a₀ i N) = a₀ i := by
  let g := p.jump x ⬝ᵥ vector ((itinerary M₀ i).take N)
  have he (a) (ha : a ∈ piece r₀.top a₀ i) : (p.iet x)^[N] a = a+g := by
    have h₀ := read_letter h hp hw ha
    rw [← List.take_append_drop N (itinerary M₀ i)] at h₀
    obtain ⟨b,hb,_⟩ := Traverse.cut_word h₀
    have h₁ := ending hb
    rw [List.length_take,min_eq_left hn.le] at h₁
    exact h₁.trans (Edge.endpoint hp hw.positive hb)
  have heq : level p r₀ x a₀ i N = (· + -g) ⁻¹' piece r₀.top a₀ i := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      rw [Set.mem_preimage,he b hb,add_neg_cancel_right]
      exact hb
    intro ha
    exact ⟨a + -g,ha,(he _ ha).trans (neg_add_cancel_right a g)⟩
  rw [heq]
  refine ⟨measurableSet_Ico.preimage (measurable_id'.add_const _),?_⟩
  rw [measureReal_def,measure_preimage_add_right,← measureReal_def]
  exact Traverse.part_length _ (h.width_iff.mp hw).1 _

end Ford
end Riding
end Defect
end PMix.Fixed
