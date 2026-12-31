module

public import PCoeff.ChimeBand
public import PCoeff.ChimeWrap

/-! # A nontrivial return branch quantizes the displacement -/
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


namespace Chime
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


theorem Branch.close (h : Branch W P p x i a b r c)
    (Z : Floor W p x z d P) (hA : Calibrated Z hm K) (hK : 0 ≤ K)
    (hg : 8*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (hd : 8*|s| ≤ x i)
    (hc : 32*K*error W s t*|p.jump x i| <
      x i*height p z i*min c (|p.jump x i|-c)) :
    ∃ j : ℤ, x i*height p z i * |s+j*p.jump x i| ≤ 32*K*error W s t*|p.jump x i| := by
  obtain ⟨e,he,j,hj⟩ := wrap hg' 0 s 0
  rw [sub_zero] at hj
  rw [Set.mem_Ico,zero_add] at he
  have H := h.cost Z hA hK hg hg' hd hj ⟨he.1,he.2.le⟩ t
  rw [Chime.margin,mul_min_of_nonneg _ _ (mul_nonneg (Z.widths i).le (Z.high i).le)] at H
  have H' := (min_le_iff.mp H).resolve_left hc.not_ge
  rw [mul_min_of_nonneg _ _ (mul_nonneg (Z.widths i).le (Z.high i).le)] at H'
  rcases min_le_iff.mp H' with h₁|h₁
  · exact ⟨j,by rw [← hj,abs_of_nonneg he.1]; exact h₁⟩
  have he' : |e - (|p.jump x i|)| = |p.jump x i|-e := by
    rw [abs_of_nonpos (sub_nonpos.mpr he.2.le),neg_sub]
  rcases le_total 0 (p.jump x i) with hp|hp
  · exact ⟨j-1,by
      rw [show s+((j-1:ℤ):ℝ)*p.jump x i = e-|p.jump x i| by
        rw [Int.cast_sub,Int.cast_one,hj,abs_of_nonneg hp]; ring,he']; exact h₁⟩
  exact ⟨j+1,by
    rw [show s+((j+1:ℤ):ℝ)*p.jump x i = e-|p.jump x i| by
      rw [Int.cast_add,Int.cast_one,hj,abs_of_nonpos hp]; ring,he']; exact h₁⟩

end Chime
end Riding
end Defect
end PMix.Fixed
