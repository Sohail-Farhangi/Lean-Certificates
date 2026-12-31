module

public import PCoeff.SprayRemnant

/-! # Subadditivity of the mass far from every marked visit -/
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


namespace Spray
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake Prism.Shape Traverse.Region Return
variable {J D n₁ : ℕ} {M₀ : List (Arrow (Fin k))}


theorem finite (z : Fin k → ℝ) (l : Fin k) (r : ℝ) (U : List (Fin k)) :
    volume (remote z l r U) ≠ ∞ :=
  measure_ne_top_of_subset (fun _ h ↦ h.1) measure_Ico_lt_top.ne

theorem bound (hz : ∀ i, 0 < z i) (l : Fin k) (r : ℝ) (U : List (Fin k)) :
    volume.real (remote z l r U) ≤ Edge.cost z U := by
  have he : remote z l r U ⊆ Ico 0 (Edge.cost z U) := fun _ h ↦ h.1
  refine (measureReal_mono he measure_Ico_lt_top.ne).trans_eq ?_
  simp [measureReal_def,Real.volume_Ico,cost_nn hz U]

theorem stack (z : Fin k → ℝ) (l : Fin k) (r : ℝ) (U V : List (Fin k)) :
    volume.real (remote z l r (U++V)) ≤
      volume.real (remote z l r U) + volume.real (remote z l r V) := by
  let E := (· + -(Edge.cost z U)) ⁻¹' remote z l r V
  have hE : volume E = volume (remote z l r V) := measure_preimage_add_right ..
  have hf : volume E ≠ ∞ := hE.trans_ne (finite _ _ _ _)
  have hi : remote z l r (U++V) ⊆ remote z l r U ∪ E := by
    rintro y ⟨hy,hn⟩
    rw [cost_add] at hy
    rcases lt_or_ge y (Edge.cost z U) with h|h
    · left
      refine ⟨⟨hy.1,h⟩,?_⟩
      rintro ⟨A,B,rfl,ha⟩
      exact hn ⟨A,B++V,by simp,ha⟩
    right
    change y + -Edge.cost z U ∈ remote z l r V
    refine ⟨⟨by linarith only [h],by linarith only [hy.2]⟩,?_⟩
    rintro ⟨A,B,rfl,ha⟩
    refine hn ⟨U++A,B,by simp,?_⟩
    rwa [cost_add,show Edge.cost z U + Edge.cost z A - y =
      Edge.cost z A - (y + -Edge.cost z U) by ring]
  refine (measureReal_mono hi (measure_union_ne_top (finite _ _ _ _) hf)).trans
    ((measureReal_union_le ..).trans_eq ?_)
  simp only [measureReal_def,hE]

end Spray
end Riding
end Defect
end PMix.Fixed
