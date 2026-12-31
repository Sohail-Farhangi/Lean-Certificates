module

public import PCoeff.WindPair

/-! # Area of consecutive disjoint copies of a lane -/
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


namespace Gust
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}


def copies (G : Set ℝ) (g : ℝ) (M : ℕ) :=
  ⋃ m ∈ Finset.range M, (· + -((m:ℝ)*g)) ⁻¹' G

theorem copies_size (hG : MeasurableSet G) (hs : G ⊆ Ico a (a+g)) (hg : 0 ≤ g) (M : ℕ) :
    volume.real (copies G g M) = M*volume.real G := by
  have hf : volume G ≠ ∞ := measure_ne_top_of_subset hs measure_Ico_lt_top.ne
  rw [copies,measureReal_biUnion_finset _ (fun m _ ↦ hG.preimage
    (measurable_id'.add_const _)) (fun m _ ↦ by rw [measure_preimage_add_right]; exact hf)]
  · simp only [measureReal_def,measure_preimage_add_right,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
  intro m _ n _ hmn
  apply Set.disjoint_left.mpr
  intro w hw hw'
  have hb : w + -((m:ℝ)*g) ∈ Ico a (a+g) := hs hw
  have hc : w + -((n:ℝ)*g) ∈ Ico a (a+g) := hs hw'
  rcases lt_or_gt_of_ne hmn with h|h
  · have h' : (m:ℝ)+1 ≤ n := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h' hg,hb.2,hc.1]
  have h' : (n:ℝ)+1 ≤ m := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right h' hg,hc.2,hb.1]

end Gust
end Riding
end Defect
end PMix.Fixed
