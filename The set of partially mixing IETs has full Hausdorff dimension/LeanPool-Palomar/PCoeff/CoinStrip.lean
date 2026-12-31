module

public import PCoeff.CoinFlip
public import PCoeff.CoinUniform

/-! # Stripping off a bounded suffix via the invariant alternating form -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Coin
open PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {ι : Type*} {k : ℕ} {A : ι → Square k} {J J' M N : Square k} {δ ε t : ℝ}


theorem undo_mono [NeZero k] (J : Square k) (hd : 0 < δ) {a b u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a ≤ u) (hv : b ≤ v) :
    undo J δ a b ≤ undo J δ u v := by
  have hp := factor_pos J hd
  have hv' := hb.trans hv
  unfold undo
  gcongr

theorem strip [NeZero k] (hJ : Jᵀ = -J) (hu : IsUnit J)
    (hd : 0 < δ) (hM : Controlled J δ M) (hN : Controlled J δ N)
    (h : Controlled J δ (M*N)) {a b : ℝ}
    (hn : second N ≤ a) (hw : second (M*N) ≤ b) :
    second M ≤ undo J δ a b := by
  apply (prefix_bound hJ hu hM.symp hN.symp hd hM.nonneg hM.big hM.spread
    hN.nonneg hN.pos h.pos).trans
  exact undo_mono J hd hN.nonneg.second_ge h.nonneg.second_ge hn hw

end Coin

end PMix.Fixed
