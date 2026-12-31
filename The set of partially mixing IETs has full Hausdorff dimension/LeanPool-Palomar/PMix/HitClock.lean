module

public import PMix.Alignment
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Order.Field

/-! # Synchronizing aligned integer return times (§15)

The absolute count v need only be found once, at one depth on one itinerary.
At every other depth the injective limiting row forces the count to be M v.
This is an identity in ℤ and not an estimate for the normalized clocks.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix
namespace PMix.Clock

variable {ι : Type} [Fintype ι]

def read (r : ι → ℝ) (v : ι → ℤ) : ℝ := r ⬝ᵥ fun i ↦ (v i : ℝ)

theorem read_injective {r : ι → ℝ}
    (h : ∀ v : ι → ℤ, v ≠ 0 → read r v ≠ 0) : Function.Injective (read r) := by
  intro u v he
  by_contra hn
  apply h (u - v) (sub_ne_zero.mpr hn)
  simp only [read, Pi.sub_apply, Int.cast_sub, ← Pi.sub_def, dotProduct_sub]
  exact sub_eq_zero.mpr he

theorem read_product (r : ι → ℝ) (M : Matrix ι ι ℤ) (v : ι → ℤ) :
    read r (M *ᵥ v) = read (r ᵥ* M.map (Int.cast : ℤ → ℝ)) v := by
  unfold read
  rw [← Matrix.dotProduct_mulVec]
  simp [Matrix.mulVec, dotProduct]

theorem read_scaled {r r' : ι → ℝ} {M : Matrix ι ι ℤ} {s : ℝ}
    (h : r' ᵥ* M.map (Int.cast : ℤ → ℝ) = s • r) (v : ι → ℤ) :
    read r' (M *ᵥ v) = s * read r v := by
  rw [read_product, h]
  simp [read, dotProduct, Finset.mul_sum, mul_assoc]

section
variable [DecidableEq ι]
variable {r r' : ι → ℝ} {M N : Matrix ι ι ℤ} {s t : ℝ}
variable (hinv : M * N = 1) (hs : s ≠ 0)
  (hrow : r' ᵥ* M.map (Int.cast : ℤ → ℝ) = s • r)
include hinv hs hrow

theorem recover {C : ι → ℤ} (hC : read r' C = s * t) : read r (N *ᵥ C) = t := by
  apply mul_left_cancel₀ hs
  rw [← read_scaled hrow, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, hC]

theorem synchronize (hi : Function.Injective (read r)) {v C : ι → ℤ}
    (hv : read r v = t) (hC : read r' C = s * t) : C = M *ᵥ v := by
  have he := hi ((recover hinv hs hrow hC).trans hv.symm)
  rw [← he, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

theorem synchronize_time (hi : Function.Injective (read r)) {v C : ι → ℤ}
    (hv : read r v = t) (hC : read r' C = s * t)
    {u u' : ι → ℤ} (hu : u' ᵥ* M = u) : u' ⬝ᵥ C = u ⬝ᵥ v := by
  rw [synchronize hinv hs hrow hi hv hC, Matrix.dotProduct_mulVec, hu]

end

/-- The old signed integer time is eventually positive. -/
theorem time_escapes {H : ℕ → ℝ} {h : ℕ → ι → ℤ} {r : ι → ℝ}
    (hH : Tendsto H atTop atTop)
    (hr : ∀ i, Tendsto (fun j ↦ (h j i : ℝ) / H j) atTop (𝓝 (r i)))
    {v : ι → ℤ} (hv : 0 < read r v) :
    Tendsto (fun j ↦ h j ⬝ᵥ v) atTop atTop := by
  have hl : Tendsto (fun j ↦ read (fun i ↦ (h j i : ℝ) / H j) v)
      atTop (𝓝 (read r v)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ (hr i).mul_const (v i : ℝ)
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  refine (hH.atTop_mul_pos hv hl).congr' ?_
  filter_upwards [hH.eventually (eventually_gt_atTop (0 : ℝ))] with j hj
  simp only [read, dotProduct, Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ hj.ne',
    Int.cast_sum, Int.cast_mul]

theorem toNat_escapes {u : ℕ → ℤ} (h : Tendsto u atTop atTop) :
    Tendsto (fun j ↦ (u j).toNat) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [h.eventually_ge_atTop (n : ℤ)] with j hj
  change n ≤ (u j).toNat
  omega

end PMix.Clock
