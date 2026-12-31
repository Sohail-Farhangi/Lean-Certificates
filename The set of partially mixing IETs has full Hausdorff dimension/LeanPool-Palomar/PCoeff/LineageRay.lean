module

public import PCoeff.LineageDual

/-! # Initial height is forgotten uniformly along a fixed finite alphabet -/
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


theorem dual_limit (reg : Fit D δ U.initialHeight ω) (x y : ℕ → Row (n+2))
    (hx : ∀ b, x b ∈ simplex (n+2)) (hy : ∀ b, y b ∈ simplex (n+2))
    (hx₀ : ∀ i, 0 < x 0 i) (hy₀ : ∀ i, 0 < y 0 i)
    (sx : ∀ b, x (b+1) = ray (U.mat (ω b)) (x b))
    (sy : ∀ b, y (b+1) = ray (U.mat (ω b)) (y b)) :
    Tendsto (fun b ↦ dist (x b) (y b)) atTop (𝓝 0) := by
  obtain ⟨c,hc,hl,ha⟩ := U.dual_ratio
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, t ≤ x 0 i :=
    eventually_all.mpr fun i ↦ mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hx₀ i))
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, t ≤ y 0 i :=
    eventually_all.mpr fun i ↦ mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hy₀ i))
  obtain ⟨d,hd,H₁,H₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h₁.and h₂)).exists
  have hd' : 0 < d := hd
  have hs := sub_pos.mpr hl
  have hu : Tendsto (fun b : ℕ ↦ (1-c)^b * (d⁻¹*d⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs.le
      (sub_lt_self _ hc)).mul_const (d⁻¹*d⁻¹)
  refine squeeze_zero (fun b ↦ dist_nonneg) (fun b ↦ ?_) hu
  refine Close.dist ?_ (by positivity) (hx b) (hy b)
  induction b with
  | zero =>
    rw [pow_zero,one_mul]
    exact close_of_floor (hx 0) (hy 0) hd' H₁ H₂
  | succ b ih =>
    rw [sx,sy,pow_succ',mul_assoc]
    exact ih.project (by positivity) hc.le hl.le (hx b) (hy b)
      (fun i j ↦ (U.mat_positive _ j i).le) (fun i ↦ zero_lt_one.trans_le
        ((reg.rich.adm _).grows i)) (overlap_of_row (hy b) (ha _))

end Atlas

end PMix.Lineage
