module

public import PCoeff.MeterBalance

/-! # A comparison at large scaled time forces many entrances -/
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


namespace Meter
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}


theorem charge (hK : 0 < K) (ha : 0 < a) (ha' : a ≤ K) (hf : 2*K*b ≤ a)
    (hg : 0 < g) (ht : 0 ≤ t)
    (he : ∀ N : ℕ, ∀ τ : ℝ, 0 ≤ τ → N*τ ≤ t → 2*a ≤ τ*g →
      N*(a-K*b) ≤ K*(c+2)) : t*g ≤ 4*K*(c+3) := by
  let τ := 2*a/g
  have hτ : 0 < τ := by unfold τ; positivity
  have h₀ : τ*g = 2*a := div_mul_cancel₀ _ hg.ne'
  let N := ⌊t/τ⌋₊
  have h₁ : N*τ ≤ t := (le_div_iff₀ hτ).mp (Nat.floor_le (by positivity))
  have h₂ : t < (N+1:ℝ)*τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)
  have h₃ := he N τ hτ.le h₁ h₀.ge
  have h₄ := mul_lt_mul_of_pos_right h₂ hg
  rw [mul_assoc,h₀] at h₄
  linarith only [h₃,h₄,ha',hK,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) N)]

theorem magnitude [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (Z : Floor W p x z d P) (hd : 0 < d) (hc : Calibrated Z hm K) (hk : 0 < K)
    (hx : Independent x) (hf : Grid f) (hs : x ⬝ᵥ f = s) (hl : |s| ≤ x l)
    (hg : |p.jump x l| ≤ x l) (hg' : 0 < |p.jump x l|) (ht : 0 ≤ t)
    (hb : 2*K*error W s t ≤ x l*height p z l) :
    t*|p.jump x l| ≤ 4*K*(|f l|+3) := by
  have ha := area (l:=l) hc measurableSet_Ico Subset.rfl
  rw [Real.volume_real_Ico,sub_zero,max_eq_left (Z.widths l).le] at ha
  have ha' : x l*height p z l ≤ K := by
    rw [← ha]
    exact mul_le_of_le_one_right hk.le
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  refine charge hk (mul_pos (Z.widths l) (Z.high l)) ha' hb hg' ht ?_
  intro N τ hτ ht' hT
  rcases le_total (R p x l) (L p x l) with h|h
  · exact balance (β:=false) Z hd hc hk hx hf hs hl hg h hτ ht' hT
  exact balance (β:=true) Z hd hc hk hx hf hs hl hg h hτ ht' hT

end Meter
end Riding
end Defect
end PMix.Fixed
