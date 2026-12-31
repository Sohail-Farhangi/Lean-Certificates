module

public import PCoeff.MeterSampled
public import PCoeff.MeterUniform
public import PCoeff.MeterExpectation
public import PCoeff.MeterCover

/-! # A lower bound on the common entry coefficient by averaging -/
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


theorem balance [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (Z : Floor W p x z d P) (hd : 0 < d) (hc : Calibrated Z hm K) (hk : 0 < K)
    (hx : Independent x) (hf : Grid f) (hs : x ⬝ᵥ f = s) (hl : |s| ≤ x l)
    (hg : |p.jump x l| ≤ x l) (hp : Keel.Facing β (L p x l) (R p x l))
    (hτ : 0 ≤ τ) (ht : N*τ ≤ t) (hT : 2*(x l*height p z l) ≤ τ*|p.jump x l|) :
    N*(x l*height p z l-K*error W s t) ≤ K*(|f l|+2) := by
  let A := inside P p x z l (Ico 0 (x l))
  have ha : MeasurableSet A := inside_meas Z hm measurableSet_Ico Subset.rfl
  have hb : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) hτ).trans ht
  have h : ∀ᵐ q ∂μ, q ∉ miss W s t → ticks W A τ q N ≤ |f l|+2 := by
    filter_upwards [cover hc hk] with q hq
    obtain ⟨i,u,hu,y,hy,rfl⟩ := hq
    intro hm'
    obtain ⟨j,v,b,c,hv,hb',he,_,h₁⟩ := segment Z hg hp hu hy hb
    have h₂ := sampled Z hx hg hp hu hy hv hb' he h₁ Subset.rfl hτ ht hT
    have h₃ := (abs_le.mp (Meter.uniform Z hd hx hu hv hy hb' he hm' hl hf hs h₁)).2
    have h₄ : Keel.sign β*f l ≤ |f l| := by
      cases β
      · simpa [Keel.sign] using le_abs_self (f l)
      simpa [Keel.sign] using neg_le_abs (f l)
    exact h₂.trans (by linarith only [h₃,h₄])
  have h₅ := expectation W ha (Defect.measurable ..) (by positivity) h
  have h₆ : K * μ.real A = x l * height p z l := by
    simpa only [Real.volume_real_Ico,sub_zero,max_eq_left (Z.widths l).le] using
      area (l:=l) hc measurableSet_Ico Subset.rfl
  rw [← h₆,error]
  linarith only [mul_le_mul_of_nonneg_left h₅ hk.le]

end Meter
end Riding
end Defect
end PMix.Fixed
