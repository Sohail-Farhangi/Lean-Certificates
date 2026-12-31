module

public import PCoeff.WindLinks

/-! # Area bound for pairings with no condition on connector length -/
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


namespace Windward
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}


omit [IsFiniteMeasure μ] in
theorem pair {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {C₁ C₂ : Y → X} {B' : Set Y} {K : ℝ}
    (Z : Floor W p x z d P) (hd : 0 < d)
    (hs : Simple p) (hx : Independent x) (hi : Terminal p.top l ∨ Terminal p.bottom l)
    (hk : k < N) (he : 0 < |s|) (hg : 0 < |p.jump x l|) (hl : |p.jump x l| ≤ N*|s|)
    (hw : |p.jump x l| ≤ x l) (hf : Keel.Facing β (L p x l) (R p x l)) (t : ℝ)
    (hK : 0 ≤ K)
    (h₁ : ∀ A, MeasurableSet A → ν.real (B' ∩ C₁ ⁻¹' A) ≤ K * μ.real A)
    (h₂ : ∀ A, MeasurableSet A → ν.real (B' ∩ C₂ ⁻¹' A) ≤ K * μ.real A)
    (hL : ∀ w ∈ B', Link W P p x z l β s N (C₁ w) (C₂ w)) :
    ν.real B' ≤ 8*K*N*N*error W s t := by
  obtain ⟨A,hA,ha,hc⟩ := cover_links Z hd hs hx hi hk he hg hl hw hf t
  have h : B' ⊆ (B' ∩ C₁ ⁻¹' A) ∪ (B' ∩ C₂ ⁻¹' A) := by
    intro w h
    exact (hc _ _ (hL w h)).imp (fun hh ↦ ⟨h,hh⟩) (fun hh ↦ ⟨h,hh⟩)
  refine (measureReal_mono h).trans ((measureReal_union_le ..).trans
    ((add_le_add (h₁ A hA) (h₂ A hA)).trans ?_))
  rw [Nat.cast_mul] at ha
  linarith only [mul_le_mul_of_nonneg_left ha hK]

end Windward
end Riding
end Defect
end PMix.Fixed
