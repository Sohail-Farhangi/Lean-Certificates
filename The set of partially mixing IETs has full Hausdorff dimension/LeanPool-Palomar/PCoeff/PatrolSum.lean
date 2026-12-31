module

public import PCoeff.PatrolRecord
public import PCoeff.MeterMean

/-! # Cost of losing every sampled visit -/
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


namespace Patrol
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter


variable {D : Set X}

theorem estimate (W : Axes μ) (ha : MeasurableSet A) (hd : MeasurableSet D)
    (hk : 0 ≤ K) (hτ : 0 ≤ τ) (ht : N*τ = t)
    (hs : ∀ᵐ q ∂μ, q ∈ D → N*a ≤ 24*K*ticks W A τ q N)
    (hl : ∀ r ∈ Icc 0 t, μ.real (D ∩ W.V.move r ⁻¹' A) ≤ b)
    (hN : 0 < N) : a*μ.real D ≤ 24*K*b := by
  let S (n : ℕ) := D ∩ W.V.move ((n+1:ℝ)*τ) ⁻¹' A
  let F (n : ℕ) := (S n).indicator (fun _ ↦ (1:ℝ))
  have hS (n) : MeasurableSet (S n) := hd.inter (ha.preimage (W.ver _).measurable)
  have hF (n) : Integrable (F n) μ := (integrable_const _).indicator (hS n)
  have hb : (∫ q, ∑ n ∈ Finset.range N, F n q ∂μ) ≤ N*b := by
    rw [integral_finsetSum _ (fun n _ ↦ hF n)]
    refine le_trans (b:=∑ _n ∈ Finset.range N, b)
      (Finset.sum_le_sum fun n hn ↦ ?_) (by simp)
    rw [show (∫ q, F n q ∂μ) = μ.real (S n) from integral_indicator_one (hS n)]
    apply hl
    refine ⟨by positivity,?_⟩
    rw [← ht]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hn)) hτ
  have hI := ((integrable_const (μ:=μ) (N*a:ℝ)).indicator hd)
  have hJ := (integrable_finsetSum (Finset.range N) (fun n _ ↦ hF n)).const_mul (24*K)
  have hm := integral_mono_ae hI hJ (by
    filter_upwards [hs] with q hq
    by_cases h : q ∈ D
    · rw [Set.indicator_of_mem h]
      refine (hq h).trans_eq ?_
      apply congrArg (fun z : ℝ ↦ 24*K*z)
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hm : W.V.move ((n+1:ℝ)*τ) q ∈ A
      · have he : q ∈ S n := ⟨h,hm⟩
        exact (Set.indicator_of_mem hm _).trans (Set.indicator_of_mem he (fun _ ↦ (1:ℝ))).symm
      have he : q ∉ S n := fun h ↦ hm h.2
      exact (Set.indicator_of_notMem hm _).trans (Set.indicator_of_notMem he (fun _ ↦ (1:ℝ))).symm
    simp [F,S,Set.indicator,h])
  rw [integral_indicator hd,setIntegral_const,smul_eq_mul,integral_const_mul] at hm
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast hN)
  linarith only [hm,mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 24*K by positivity)]

end Patrol
end Riding
end Defect
end PMix.Fixed
