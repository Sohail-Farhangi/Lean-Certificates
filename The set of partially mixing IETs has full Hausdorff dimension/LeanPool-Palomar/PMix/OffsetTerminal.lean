module

public import PMix.OffsetCounts

/-! # The uniform escape constant for a whole overlap

At the intermediate depth use the column multiplicities, charge the portion
of height omitted in every occurrence, then charge the horizontal error on
the whole original rectangle. Charging it even off the retained heights
avoids normalizing by the length of a varying overlap.
-/

@[expose] public section
noncomputable section
open Filter
namespace PMix.Offset
variable {P : Constants} {S r B U : ℝ}

namespace Column

theorem charge_height (C : Column P S r)
    {full keep : Fin P.d → ℝ}
    (hloss : ∀ i, full i ≤ keep i + P.D * |B|) :
    (∑ i, C.width i * full i) ≤ (∑ i, C.width i * keep i) + P.D * |B| := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ mul_le_mul_of_nonneg_left (hloss i) (C.width_pos i).le)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, C.normalized, one_mul] at h
  exact h

theorem charge_horizontal (C : Column P S r) (hs : 0 < S) (keep : Fin P.d → ℝ) (q : ℝ) :
    (∑ i, (C.N i / S) * (keep i - q * C.height i)) =
      (∑ i, (C.N i / S) * keep i) - q * r := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  calc
    _ = ∑ i, (q/S) * (C.N i * C.height i) := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [← Finset.mul_sum, ← C.expand]; field_simp

theorem lower (C : Column P S r) (hs : 0 < S) (hr : P.lo ≤ r) (hr' : r ≤ P.hi)
    (hB : |B| ≤ P.ε) (hU : 2 / U ≤ P.γ)
    {full keep : Fin P.d → ℝ} (hnn : ∀ i, 0 ≤ keep i)
    (hloss : ∀ i, full i ≤ keep i + P.D * |B|)
    (hdisp : P.κ ≤ ∑ i, C.width i * full i) :
    P.γ * r ≤ ∑ i, (C.N i / S) * (keep i - (2/U) * C.height i) := by
  have hD := (mul_le_mul_of_nonneg_left hB P.diam.le).trans P.eps_error.le
  have hmean : P.κ / 2 ≤ ∑ i, C.width i * keep i := by
    linarith only [hD, hdisp, C.charge_height hloss]
  have hsum := (mul_le_mul_of_nonneg_left hmean P.c_pos.le).trans (C.weighted_sum hs hr keep hnn)
  have hγ : P.γ * P.hi = P.c * P.κ / 4 := by
    have hh := P.high
    unfold Constants.γ
    field_simp
  have hm := (mul_le_mul_of_nonneg_left hr' P.gamma_pos.le).trans_eq hγ
  have herr := mul_le_mul_of_nonneg_right hU (P.low.le.trans hr)
  rw [C.charge_horizontal hs]
  linarith only [hsum, hm, herr]

end Column

/-- The geometric input at a chosen intermediate depth. The full and retained
quantities are vertical integrals of horizontal averages. The scale factor
w includes the horizontal width and any fixed Jacobian of the original cell.
Each comparison need only hold on a sufficiently late tail. -/
structure Retained (P : Constants) (S r B w : ℝ) (U I : ℕ → ℝ) where
  column : Column P S r
  full : ℕ → Fin P.d → ℝ
  keep : ℕ → Fin P.d → ℝ
  nonneg : ∀ k i, 0 ≤ keep k i
  loss : ∀ k i, full k i ≤ keep k i + P.D * |B|
  displacement : ∀ᶠ k in atTop, P.R ≤ U k * |B| →
    P.κ ≤ ∑ i, column.width i * full k i
  comparison : ∀ᶠ k in atTop,
    w * (∑ i, (column.N i / S) * (keep k i - (2 / U k) * column.height i)) ≤ I k

variable {w : ℝ} {I : ℕ → ℝ}

theorem Retained.mean {U : ℕ → ℝ} (H : Retained P S r B w U I)
    (hs : 0 < S) (hr : P.lo ≤ r) (hr' : r ≤ P.hi) (hw : 0 ≤ w)
    (hB : 0 < |B|) (hB' : |B| ≤ P.ε) (hU : Tendsto U atTop atTop)
    {a : ℝ} (ha : a ≤ w * r) : ∀ᶠ k in atTop, P.γ * a ≤ I k := by
  filter_upwards [hU.eventually (eventually_gt_atTop 0),
    hU.eventually (eventually_ge_atTop (2 / P.γ)),
    (hU.atTop_mul_const hB).eventually (eventually_ge_atTop P.R),
    H.displacement, H.comparison] with k hk hq ht hd hc
  have hu : 2 / U k ≤ P.γ := (div_le_iff₀ hk).mpr
    (by simpa only [mul_comm] using (div_le_iff₀ P.gamma_pos).mp hq)
  have hlow := H.column.lower hs hr hr' hB' hu (H.nonneg k) (H.loss k) (hd ht)
  exact ((mul_le_mul_of_nonneg_left ha P.gamma_pos.le).trans_eq
    (show P.γ * (w * r) = w * (P.γ * r) by ring)).trans
    ((mul_le_mul_of_nonneg_left hlow hw).trans hc)

end PMix.Offset
