module

public import PCoeff.LineagePass
public import PMix.RowRay

/-! # Simultaneous contraction of the dual projective actions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
variable (U : Atlas n)

open PMix.Fixed PMix.Fixed.Tape PMix.Fixed.Beds
variable {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}


open scoped Topology

theorem dual_ratio :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ a i j t, c * (U.mat a)ᵀ i t ≤ (U.mat a)ᵀ i j := by
  have h : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ a i j t,
      c * (U.mat a)ᵀ i t ≤ (U.mat a)ᵀ i j := by
    refine eventually_all.mpr fun a ↦ eventually_all.mpr fun i ↦
      eventually_all.mpr fun j ↦ eventually_all.mpr fun t ↦ ?_
    have h₀ : (0:ℝ) * (U.mat a)ᵀ i t < (U.mat a)ᵀ i j := by
      rw [zero_mul]; exact U.mat_positive a j i
    have ht : Tendsto (fun c : ℝ ↦ c * (U.mat a)ᵀ i t) (𝓝[>] 0)
        (𝓝 (0 * (U.mat a)ᵀ i t)) := (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    exact ht.eventually (ge_mem_nhds h₀)
  obtain ⟨c,hc,H⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, c ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)).and h).exists
  exact ⟨c,hc.1,hc.2,H⟩

end Atlas

end PMix.Lineage
