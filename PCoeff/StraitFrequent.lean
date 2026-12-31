module

public import PCoeff.StraitExcess

/-! # High frequency forces a visit to a prescribed large fraction -/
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


namespace Strait
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}


variable {A₀ : Set X}

theorem frequent (hh : Plentiful W A s t a K) (hK : 0 < K)
    (ha : 0 < a) (hb : MeasurableSet A₀)
    (hd : 192*K*μ.real A₀ ≤ a) (he : error W s t ≤ 1/8) :
    ∃ E : Set X, MeasurableSet E ∧ μ.real E ≤ 1/4 ∧
      ∀ᵐ q ∂μ, q ∉ E → ∃ r ∈ Icc 0 t, W.V.move r q ∈ A \ A₀ := by
  obtain ⟨N,τ,hn,hτ,rfl,h⟩ := hh
  refine ⟨miss W s (N*τ) ∪ excess W A₀ a K τ N,
    (Defect.measurable ..).union (excess_meas W hb ..),?_,?_⟩
  · have hc : μ.real (excess W A₀ a K τ N) ≤ 1/8 := by
      apply le_of_mul_le_mul_left _ ha
      linarith only [hd,excess_bound W hb a hK τ hn]
    apply (measureReal_union_le ..).trans
    unfold error at he
    linarith only [he,hc]
  filter_upwards [h] with q hq
  intro hq'
  by_contra h₀
  have h₁ : ticks W A τ q N ≤ ticks W A₀ τ q N := by
    apply Finset.sum_le_sum
    intro n hN
    have ht : (n+1:ℝ)*τ ∈ Icc 0 (N*τ) :=
      ⟨by positivity,mul_le_mul_of_nonneg_right (by exact_mod_cast
        (Finset.mem_range.mp hN : n+1 ≤ N)) hτ⟩
    by_cases h₃ : W.V.move ((n+1:ℝ)*τ) q ∈ A
    · have h₄ : W.V.move ((n+1:ℝ)*τ) q ∈ A₀ := by
        by_contra h₅
        exact h₀ ⟨_,ht,h₃,h₅⟩
      rw [indicator_of_mem h₃,indicator_of_mem h₄]
    rw [indicator_of_notMem h₃]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  exact hq' (Or.inr ((hq (fun he ↦ hq' (Or.inl he))).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))))

end Strait
end Riding
end Defect
end PMix.Fixed
