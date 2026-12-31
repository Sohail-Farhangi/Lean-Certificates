module

public import PCoeff.GustRepeats

/-! # The translated stain adds no bad lanes on the central band -/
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


theorem clean (Z : Floor W p x z d P)
    (hu : room (x i) (need N*|s|) u)
    (hy : y ∈ Ico 0 (height p z i))
    (ha : |n₁*p.jump x i| ≤ (N+1)*|s|)
    (hc : P (L p x i+u) y ∉ PathCost.faults W s t (N*N)) :
    P (L p x i+u) y ∉ stain W s t (-(n₁:ℝ)*height p z i) (N*N) := by
  have he : ↑(N*N:ℕ)*|s| ≤ need N*|s| := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by unfold need; linarith [Nat.cast_nonneg (α:=ℝ) N])
      (abs_nonneg _)
  have hu' : room (x i) (↑(N*N:ℕ)*|s|) u :=
    ⟨he.trans hu.1,(add_le_add_right he _).trans_lt hu.2⟩
  have hv := hu.shift (a:=(↑(-(n₁:ℤ)):ℝ)*p.jump x i) (e':=↑(N*N:ℕ)*|s|)
    (by
      rw [Int.cast_neg,Int.cast_natCast,neg_mul,abs_neg,Nat.cast_mul]
      unfold need
      linarith only [ha,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (abs_nonneg s)])
  apply not_or.mpr
  refine ⟨hc,?_⟩
  rw [mem_preimage,show -(n₁:ℝ) = (↑(-(n₁:ℤ)):ℝ) by simp,signed_roll Z
    (hu'.mem (by positivity)) (hv.mem (by positivity)),← faults_iff Z hu' hv hy hy (n₂:=-(n₁:ℤ)) rfl]
  exact hc

end Gust
end Riding
end Defect
end PMix.Fixed
