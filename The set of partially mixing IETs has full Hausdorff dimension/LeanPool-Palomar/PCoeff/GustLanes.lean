module

public import PCoeff.GustChain
public import PCoeff.GustCopies

/-! # Bad lanes and their repeated copies -/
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


theorem faults_iff (Z : Floor W p x z d P)
    (hu : room (x i) (N*|s|) u) (hv : room (x i) (N*|s|) v)
    (hy : y ∈ Ico 0 (height p z i)) (hb : b ∈ Ico 0 (height p z i))
    (he : v = u+n₂*p.jump x i) :
    P (L p x i+u) y ∈ PathCost.faults W s t N ↔ P (L p x i+v) b ∈ PathCost.faults W s t N := by
  refine or_congr (failed_iff Z hu hv hy hb he)
    (failed_iff Z (s:=-s) ?_ ?_ hy hb he) <;> rwa [abs_neg]

def lanes (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (s t a : ℝ) (N : ℕ) :=
  Ico a (a+|p.jump x i|) ∩ (fun u ↦ P (L p x i+u) 0) ⁻¹' PathCost.faults W s t N

theorem copies_room (hg : 0 ≤ g) (ha : ε ≤ a) (hb : a+N*g+ε ≤ b)
    (hu : u ∈ Ico a (a+g)) (hm : M₁ < N) :
    room b ε (u+M₁*g) := by
  have h₁ : (M₁:ℝ)+1 ≤ N := by exact_mod_cast hm
  exact ⟨(ha.trans hu.1).trans (le_add_of_nonneg_right (by positivity)),by
    linarith only [hu.2,mul_le_mul_of_nonneg_right h₁ hg,hb]⟩

theorem at_jump (m : ℕ) (g : ℝ) : ∃ n : ℤ, m*|g| = (n:ℝ)*g := by
  rcases le_total 0 g with h|h
  · exact ⟨m,by rw [abs_of_nonneg h,Int.cast_natCast]⟩
  exact ⟨-(m:ℤ),by rw [abs_of_nonpos h,Int.cast_neg,Int.cast_natCast,neg_mul,mul_neg]⟩

end Gust
end Riding
end Defect
end PMix.Fixed
