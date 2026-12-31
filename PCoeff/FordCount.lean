module

public import PCoeff.FordStack

/-! # A bound for total weighted switch counts on every later cut -/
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


open scoped Classical
theorem count (h : Walk p M₀ r₀) (hp : p.Valid) (hw : Widths M₀ x a₀)
    (J : List (Arrow (Fin k))) (l i : Fin k) :
    ∑ j, ((changes J l i (itinerary M₀ j)).card:ℝ) * a₀ j ≤
      volume.real (Passage J l i p x) := by
  have hg := size h hp hw J l i
  have hf : volume ((· + -L p x i) ⁻¹' Passage J l i p x) ≠ ∞ := by
    rw [measure_preimage_add_right]
    exact measure_ne_top_of_subset (fun _ hv ↦ hv.1) measure_Ico_lt_top.ne
  have hs := measureReal_mono (iUnion_subset fun j ↦ (hg j).1) hf
  rw [measureReal_iUnion_fintype _ (fun j ↦ (hg j).2.1)
    (fun j ↦ measure_ne_top_of_subset (hg j).1 hf)] at hs
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ (hg j).2.2.symm)) (hs.trans_eq ?_)
    rw [measureReal_def,measureReal_def,measure_preimage_add_right]
  intro j o hne
  apply Set.disjoint_left.mpr
  intro a ha hb
  obtain ⟨b,hb',h₁⟩ := mem_iUnion₂.mp ha
  obtain ⟨c,hc',h₂⟩ := mem_iUnion₂.mp hb
  exact Set.disjoint_left.mp (h.level_disjoint hp hw (i:=j) (j:=o)
    (Finset.mem_range.mp (Finset.mem_filter.mp hb').1)
    (Finset.mem_range.mp (Finset.mem_filter.mp hc').1)
    (fun he ↦ hne (congrArg Prod.fst he))) h₁ h₂

end Ford
end Riding
end Defect
end PMix.Fixed
