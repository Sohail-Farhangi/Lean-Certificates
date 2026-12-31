module

public import PCoeff.GlenThrough
public import PCoeff.TraversePrefix
public import PCoeff.EdgeJump

/-! # Margins survive reading a letter at an earlier cut -/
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


theorem margin (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    (hi : itinerary M₀ i = B ++ j::C)
    (he : 0 ≤ e) (hv : room (a₀ i) e v) :
    ∃ u, follows p x B (L r₀ a₀ i+v) (L p x j+u) ∧ room (x j) e u := by
  let c := L r₀ a₀ i + p.jump x ⬝ᵥ vector B - L p x j
  have ha : ∀ w ∈ Ico 0 (a₀ i),
      follows p x B (L r₀ a₀ i+w) (L p x j+(w+c)) ∧ w+c ∈ Ico 0 (x j) := by
    intro w hw'
    have h₁ := read_letter h hp hw (cell_piece hw')
    rw [hi] at h₁
    obtain ⟨b,hB,hC⟩ := Traverse.cut_word h₁
    have hb : b = L p x j+(w+c) := by
      rw [Edge.endpoint hp hx hB]
      unfold c; ring
    rw [hb] at hB hC
    rw [follows] at hC
    have h₂ : L p x j+(w+c) ∈ Ico (L p x j) (L p x j+x j) := hC.1
    exact ⟨hB,by linarith only [h₂.1],by linarith only [h₂.2]⟩
  have hl := (ha (v-e) ⟨sub_nonneg.mpr hv.1,by linarith only [he,hv.2]⟩).2
  have hr := (ha (v+e) ⟨by linarith only [he,hv.1],hv.2⟩).2
  exact ⟨v+c,(ha _ (hv.mem he)).1,by linarith only [hl.1],by linarith only [hr.2]⟩

end Glen
end Riding
end Defect
end PMix.Fixed
