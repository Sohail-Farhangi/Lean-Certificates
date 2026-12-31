module

public import PCoeff.PathOutgoing

/-! # Shifting against the column drift preserves the entry count -/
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


namespace PathCost
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


open Traverse.Region

def Against (β : Bool) (s : ℝ) := if β then s ≤ 0 else 0 ≤ s

theorem horizontal (Z : Floor W p x z d P) (hd : 0 < d)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hy : y ∈ Ico 0 (height p z i)) (hb : b ∈ Ico 0 (height p z j))
    (he : W.H.move s (P (L p x i+u) y) = P (L p x j+v) b)
    (hi : i ≠ l) (hs : |s| ≤ x l) (ha : Against β s) :
    Count x l β i j (v-(u+s)) 0 := by
  by_cases hj : j = l
  · subst j
    cases β
    · apply mute _ (by simp [flag])
      rw [← neg_sub]
      exact (Keel.horizontal_pos Z hd hu hv hy hb he hi ⟨ha,(abs_le.mp hs).2⟩).neg
    have he' : W.H.move (-s) (P (L p x l+v) b) = P (L p x i+u) y := by
      rw [← he,← W.H.add,add_neg_cancel,W.H.zero]
    obtain ⟨f,hf,h₁,h₂⟩ := outgoing Z hd hv hu hb hy he' hi
      ⟨neg_nonneg.mpr ha,neg_le.mp (abs_le.mp hs).1⟩
    have h₃ := vector_grid [l]
    have h₄ := hf.sub ((show Grid (0 : Fin k → ℝ) from ⟨0,by ext; simp [integerRow]⟩).sub h₃)
    rw [zero_sub,sub_neg_eq_add] at h₄
    refine ⟨f+vector [l],h₄,?_,?_⟩
    · rw [dotProduct_add,h₂,vector_one,dotProduct_single,mul_one]
      ring
    simp [flag,hi,h₁,vector_one]
  apply mute _ (by simp [flag,hi,hj])
  rw [← neg_sub]
  exact (Keel.horizontal Z hd hu hv hy hb he hi hj hs).neg

end PathCost
end Riding
end Defect
end PMix.Fixed
