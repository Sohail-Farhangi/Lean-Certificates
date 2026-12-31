module

public import PCoeff.FordChange
public import PCoeff.FordWeight

/-! # Individual towers pay for all of their entrances -/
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


variable {J : List (Arrow (Fin k))}

def stack (p r : Rows (Fin k)) (x y : Fin k → ℝ) (M J : List (Arrow (Fin k))) (l i j : Fin k) :=
  ⋃ n ∈ changes J l i (itinerary M j), level p r x y j n

open scoped Classical
theorem size (h : Walk p M₀ r₀) (hp : p.Valid) (hw : Widths M₀ x a₀)
    (J : List (Arrow (Fin k))) (l i j : Fin k) :
    stack p r₀ x a₀ M₀ J l i j ⊆ (· + -L p x i) ⁻¹' Passage J l i p x ∧
    MeasurableSet (stack p r₀ x a₀ M₀ J l i j) ∧
    volume.real (stack p r₀ x a₀ M₀ J l i j) =
      (changes J l i (itinerary M₀ j)).card * a₀ j := by
  have hh (n) (hn : n ∈ changes J l i (itinerary M₀ j)) :=
    weight h hp hw (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
  have hs (n) (hn : n ∈ changes J l i (itinerary M₀ j)) :=
    land_level h hp hw (Finset.mem_filter.mp hn).2
  have hF : volume ((· + -L p x i) ⁻¹' Passage J l i p x) ≠ ∞ := by
    rw [measure_preimage_add_right]
    exact measure_ne_top_of_subset (fun _ hv ↦ hv.1) measure_Ico_lt_top.ne
  refine ⟨iUnion₂_subset hs,Finset.measurableSet_biUnion _ fun n hn ↦ (hh n hn).1,?_⟩
  rw [stack,measureReal_biUnion_finset _ (fun n hn ↦ (hh n hn).1)
    (fun n hn ↦ measure_ne_top_of_subset (hs n hn) hF)]
  · rw [Finset.sum_congr rfl (fun n hn ↦ (hh n hn).2),Finset.sum_const,nsmul_eq_mul]
  intro a ha b hb hne
  exact h.level_disjoint hp hw (i:=j) (j:=j) (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) (by simpa using hne)

end Ford
end Riding
end Defect
end PMix.Fixed
