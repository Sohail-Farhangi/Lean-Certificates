module

public import PCoeff.GlenAlign

/-! # Total length of the two potentially exceptional offsets -/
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


theorem price (hg : 0 < |g|) (hb : 4*|g| ≤ b) (hF : MeasurableSet F) (hf : volume F ≠ ∞) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume G ≠ ∞ ∧ volume.real G ≤ 2*volume.real F ∧
      ∀ a ∈ Ico 0 b, a+g ∉ Ico 0 b → a ∉ G →
        ∃ u ∈ Ico (b/4) (b/4+|g|), u ∉ F ∧ ∃ n : ℕ, u+n*g = a := by
  obtain ⟨n,hn⟩ := align hg hb
  let sets := fun r : ℝ ↦ (· + -(r*g)) ⁻¹' F
  have hm : ∀ r, MeasurableSet (sets r) :=
    fun _ ↦ hF.preimage (measurable_id'.add_const _)
  have ht : ∀ r, volume (sets r) < ∞ := by
    intro r
    unfold sets
    rw [measure_preimage_add_right]; exact hf.lt_top
  refine ⟨sets n ∪ sets (n+1), (hm _).union (hm _),(measure_union_lt_top (ht _) (ht _)).ne,
    (measureReal_union_le ..).trans_eq ?_,?_⟩
  · simp only [sets,measureReal_def,measure_preimage_add_right,two_mul]
  intro a ha he hu
  rcases hn a ha he with hh|hh
  · refine ⟨_,hh,?_,n,by ring⟩
    rw [sub_eq_add_neg]
    exact fun h ↦ hu (Or.inl h)
  refine ⟨_,hh,?_,n+1,by push_cast; ring⟩
  rw [sub_eq_add_neg]
  exact fun h ↦ hu (Or.inr h)

end Glen
end Riding
end Defect
end PMix.Fixed
