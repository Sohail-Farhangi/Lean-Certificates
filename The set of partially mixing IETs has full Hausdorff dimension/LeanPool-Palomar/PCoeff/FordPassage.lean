module

public import PCoeff.FordFirstOf
public import PCoeff.FordInitial

/-! # Marking all connecting runs at a later cut -/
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


def Passage (M : List (Arrow (Fin k))) (l i : Fin k) (r : Rows (Fin k))
    (Y : Fin k → ℝ) :=
  {v ∈ Ico 0 (Y i) | ∃ U a, i ∉ U ∧ l ∈ unfoldPath M U ∧
    follows r Y U a (L r Y i+v)}

theorem cover (h : Walk p M₀ r₀) (hp : p.Valid) (hw : Widths M₀ x a₀) (l i : Fin k) :
    Passage M₀ l i r₀ a₀ ⊆
      Entries p x l (piece r₀.top a₀ i) (L r₀ a₀ i) (a₀ i) (r₀.jump a₀ i) := by
  rintro v ⟨hv,U,a,hi,hl,hf⟩
  obtain ⟨w,V,h₁⟩ := first_of h hp hw hf hi hl (cell_piece hv)
  refine ⟨?_,(mem_land hp hw.positive).mpr ⟨w,Set.mem_univ _,V,h₁⟩⟩
  have hn : U ≠ [] := by rintro rfl; simp [unfoldPath] at hl
  let j := U.getLast hn
  have he : U = U.dropLast ++ [j] := (List.dropLast_append_getLast hn).symm
  have h₀ : i ∉ U.dropLast ++ [j] := fun hi' ↦ hi (by rwa [← he] at hi')
  have h₁ : follows r₀ a₀ (U.dropLast ++ [j]) a (L r₀ a₀ i+v) := by rwa [← he]
  have hj : j ≠ i := by intro h'; exact h₀ (by simp [h'])
  exact different (h.valid hp) (h.width_iff.mp hw).1 hj hv h₁

end Ford
end Riding
end Defect
end PMix.Fixed
