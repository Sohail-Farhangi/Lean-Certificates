module

public import PCoeff.Count
public import PCoeff.Fall

/-! # Short orbits have small probability -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}


variable {c b H : ℝ} {G : Gauge ι}

theorem short_probability (M : Readable W) {N : ℕ} (hc : 0 ≤ c)
    (h : ∀ i : ℕ, μ.real (stalls G W c i N) ≤ H) (n : ℕ) :
    μ.real (block W n 0 ⁻¹' G.short b n) * ((c-b)*n) ≤
      c*N + G.d + n*(H*(c+G.d)) := by
  refine count_bound (E := fun i ↦ stalls G W c i N) (M n 0 _)
    (fun i ↦ M _ _ _) n (add_nonneg hc G.dpos) h ?_
  intro x
  have hi := prefix_deficit W G x N hc 0 n
  have he : (∑ i ∈ Finset.range n, (stalls G W c (i:ℤ) N).indicator (fun _ ↦ c+G.d) x) =
      cost (penalty W G x c N) 0 n := by simp only [cost,penalty,zero_add]
  rw [he]
  by_cases hs : x ∈ block W n 0 ⁻¹' G.short b n
  · rw [indicator_of_mem hs]
    change G.roof n (block W n 0 x) ≤ b*n at hs
    unfold deficitAt at hi
    linarith only [hs,hi,G.dpos]
  rw [indicator_of_notMem hs]
  exact add_nonneg (add_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) G.dpos)
    (cost_nn (penalty_nn W G x N hc) _ _)

theorem concentrate {f : ℕ → ℝ} {d A : ℝ} (hd : 0 < d) (ha : 0 < A)
    (hf : ∀ n, 0 ≤ f n)
    (hb : ∀ H : ℝ, 0 < H → ∃ B : ℝ, ∀ n : ℕ, f n * (d*n) ≤ B + n*(H*A)) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ he ↦ Eventually.of_forall fun n ↦ he.trans_le (hf n),?_⟩
  intro ε he
  obtain ⟨B,hB⟩ := hb (ε*d/2/A) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (B/(ε*d/2)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h₁ := max_lt_iff.mp (hN.trans_le (Nat.cast_le.mpr hn))
  have h₂ := (div_lt_iff₀ (by positivity : 0 < ε*d/2)).mp h₁.2
  have h₃ := hB n
  rw [div_mul_cancel₀ _ ha.ne'] at h₃
  exact lt_of_mul_lt_mul_right (by linarith only [h₃,h₂]) (mul_nonneg hd.le h₁.1.le)

end Rare
end PMix.Fixed
