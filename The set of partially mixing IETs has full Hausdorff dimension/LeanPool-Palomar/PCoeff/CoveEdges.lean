module

public import PCoeff.CoveShort
public import PCoeff.TideRows

/-! # The two edge restrictions at any cut of a rank-bounded comparison -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}

open RankBand.Tide.Back


open Traverse Traverse.Region RankBand.Tide
variable {p₀ : Rows (Fin k)} {l₀ : List (Arrow (Fin k))} {x₀ : Fin k → ℝ}

theorem edges (h : Walk p₀ l₀ p) (hp : p₀.Valid) (hw : Widths l₀ x₀ x)
    (hz : product ℝ l₀ *ᵥ z ∈ interior (cone p₀))
    (ht : ∀ i, height p₀ (product ℝ l₀ *ᵥ z) i ≤ K)
    (hk : 0 ≤ K) (hg : RankBand.rim p₀ x₀ f s ≤ |s|) (hd : 0 < |s|)
    (hb : Cove.Broad x s u τ i j)
    (he : K * (|s| + volumeLoss p₀ x₀ f s) ≤ τ * |s|) :
    Edges p z i j τ := by
  have hm : min (x i) |s| + min (x j) |s| - |s| = |s| := by
    rw [min_eq_right hb.first,min_eq_right hb.second,add_sub_cancel_right]
  have hl : K * volumeLoss p₀ x₀ f s ≤ τ * |s| :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd.le) hk).trans he
  have hh := pair_rows h hp hw (interior_subset hz) ht hk hg hb.different
  simp only [hm] at hh
  refine ⟨le_of_mul_le_mul_right (hh.1.trans hl) hd,le_of_mul_le_mul_right (hh.2.trans hl) hd,?_⟩
  intro hi hj
  have hr := (RankBand.Tide.Back.paired h hp hw hz ht hk hg hb.different hi hj).1
  rw [hm] at hr
  exact le_of_mul_le_mul_right (hr.trans he) hd

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
