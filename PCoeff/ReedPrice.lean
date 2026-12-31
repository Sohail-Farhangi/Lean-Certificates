module

public import PCoeff.ReedTest
public import PCoeff.PrismNonflat

/-! # Clearance forces displacement quantization on the whole strip -/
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


namespace Reed
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}

open Gust Meter
variable {s₂ t₂ t₁ : ℝ} {j₁ : ℤ}

open Chime Mosaic
variable {m₂ m₃ : ℤ}


theorem price (Z : Floor W p x z d P) (hA : Calibrated Z hm K) (hK : 0 ≤ K)
    (hk : 4 ≤ k) (h : Rail p i) (hx : Independent x) (hs : Solitary p)
    (hg : 8*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|) (hd : 8*|s| ≤ x i)
    (hw : ∀ j, 32*K*error W s t*|p.jump x i| < x i*height p z i*x j) :
    ∃ j : ℤ, x i*height p z i * |s+j*p.jump x i| ≤ 32*K*error W s t*|p.jump x i| := by
  refine (test Z hA hK h hx hs hg hg' hd t).resolve_right fun hh ↦ ?_
  obtain ⟨v,hv,_,_⟩ := Prism.escape hk i i i
  obtain ⟨w,hw₀,hw₁,_⟩ := Prism.escape hk i v i
  have he : x w+x i+x v ≤ ∑ j, x j := by
    have hU := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({w,i,v} : Finset (Fin k)))
      (f:=x) (fun j _ _ ↦ (Z.widths j).le)
    rw [Finset.sum_insert (by simp [hw₀,hw₁]),Finset.sum_pair hv.symm] at hU
    rw [add_assoc]; exact hU
  rw [← h.last_eq x] at he
  have hL : x w ≤ L p x i - x v := by unfold L; linarith only [he]
  have hb := hh v hv
  simp only [gap h Z.widths] at hb
  rw [gap h Z.widths] at hw
  rw [mul_min_of_nonneg _ _ (mul_nonneg (Z.widths i).le (Z.high i).le)] at hb
  exact (lt_min (hw v) ((hw w).trans_le (mul_le_mul_of_nonneg_left hL
    (mul_nonneg (Z.widths i).le (Z.high i).le)))).not_ge hb

end Reed
end Riding
end Defect
end PMix.Fixed
