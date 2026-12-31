module

public import PCoeff.WakeBands

/-! # An integer jump cannot connect distinct tests -/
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


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]


theorem apart (hv : v ∈ band u a b M₁) (hs : s ∈ band u a b M₂)
    (hm : M₁ < M₂) (hn : M₂ < N) {n : ℕ} (hb : b = n*g)
    (ha : N*|a-b| < |g|) (he : ∃ m : ℤ, s-v = m*g) : False := by
  obtain ⟨h₁,h₂⟩ := consecutive hv hs hm hn
  obtain ⟨m,hm'⟩ := he
  let j := m-((M₂:ℤ)-M₁)*n
  have hj : (s-u-(M₂+1)*b)-(v-u-(M₁+1)*b) = j*g := by
    unfold j
    push_cast
    rw [hb]
    linarith only [hm']
  have ht := h₂.trans_lt ha
  rw [hj,abs_mul] at ht
  have hj' : j ≠ 0 := fun hj' ↦ h₁ (sub_eq_zero.mp (hj.trans (by rw [hj',Int.cast_zero,zero_mul]))).symm
  have hl : 1 ≤ |(j:ℝ)| := by
    have h : 1 ≤ |j| := Int.add_one_le_of_lt (abs_pos.mpr hj')
    exact_mod_cast h
  exact ht.not_ge (le_mul_of_one_le_left (abs_nonneg _) hl)

end Wake
end Riding
end Defect
end PMix.Fixed
