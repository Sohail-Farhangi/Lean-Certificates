module

public import PCoeff.WakeRoom

/-! # Adjacent tests become disjoint half-open steps after translation -/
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


def band (u a b : ℝ) (m : ℕ) :=
  Ioc (min (u+m*a+b) (u+(m+1)*a)) (max (u+m*a+b) (u+(m+1)*a))

theorem recenter (hv : v ∈ band u a b M₁) :
    v-u-(M₁+1)*b ∈ Ioc (min (M₁*(a-b)) ((M₁+1)*(a-b)))
      (max (M₁*(a-b)) ((M₁+1)*(a-b))) := by
  obtain ⟨h₁,h₂⟩ := hv
  simp only [mem_Ioc,min_lt_iff,le_max_iff] at h₁ h₂ ⊢
  constructor
  · exact h₁.imp (by intro h; linarith only [h]) (by intro h; linarith only [h])
  exact h₂.imp (by intro h; linarith only [h]) (by intro h; linarith only [h])

theorem consecutive (hv : v ∈ band u a b M₁) (hs : s ∈ band u a b M₂)
    (hm : M₁ < M₂) (hn : M₂ < N) :
    v-u-(M₁+1)*b ≠ s-u-(M₂+1)*b ∧
    |(s-u-(M₂+1)*b) - (v-u-(M₁+1)*b)| ≤ N*|a-b| := by
  have h₁ := recenter hv
  have h₂ := recenter hs
  have hm' : (M₁:ℝ)+1 ≤ M₂ := by exact_mod_cast hm
  have hn' : (M₂:ℝ)+1 ≤ N := by exact_mod_cast hn
  have hm₀ : (0:ℝ) ≤ M₁ := by positivity
  rcases le_total b a with h|h
  · have h₀ := sub_nonneg.mpr h
    have h' (m : ℕ) := mul_le_mul_of_nonneg_right
      (show (m:ℝ) ≤ m+1 by linarith) h₀
    simp only [mem_Ioc,min_eq_left (h' _),max_eq_right (h' _)] at h₁ h₂
    rw [abs_of_nonneg h₀,abs_le]
    have h₃ := mul_le_mul_of_nonneg_right hm' h₀
    exact ⟨ne_of_lt (h₁.2.trans_lt (h₃.trans_lt h₂.1)),
      by constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,
        mul_nonneg hm₀ h₀,mul_le_mul_of_nonneg_right hn' h₀]⟩
  have h₀ := sub_nonpos.mpr h
  have h' (m : ℕ) := mul_le_mul_of_nonpos_right
    (show (m:ℝ) ≤ m+1 by linarith) h₀
  simp only [mem_Ioc,min_eq_right (h' _),max_eq_left (h' _)] at h₁ h₂
  rw [abs_of_nonpos h₀,abs_le]
  have h₃ := mul_le_mul_of_nonpos_right hm' h₀
  exact ⟨ne_of_gt (h₂.2.trans_lt (h₃.trans_lt h₁.1)),
    by constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,
      mul_nonpos_of_nonneg_of_nonpos hm₀ h₀,mul_le_mul_of_nonpos_right hn' h₀]⟩

end Wake
end Riding
end Defect
end PMix.Fixed
