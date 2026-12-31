module

public import PCoeff.IslandRescue

/-! # Recovering a calibrated reduced cocycle from the two screens -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

open PMix.Tree PMix.Window.Mixed PMix.Wedge PMix.Lineage Matrix Real
open scoped Matrix
variable {k : ℕ} {A : β → Square k} {h : Row k} {δ a η t : ℝ}
    {ω : ℕ → β} {D : Settings A} {H : ℕ → Row k}


theorem rescue_fit (T : Layout Q P K) (gr : Growth A δ)
    (hg : ∀ i, LatticeAction (A i)) (hh : Direction δ h)
    (hs : SparseHits D h (plan Y Q P) ω) (hp : 0 < a) (he : 0 < η)
    (hr : Rescue Q P K (height A h ω) D.B a η) :
    ∃ R : Settings A, R.B = D.B ∧ Fit R δ h ω := by
  have ha := D.frac
  have hw := D.rad
  have hv : min 1 a * D.a ≤ D.a :=
    mul_le_of_le_one_left ha.le (min_le_left _ _)
  refine ⟨⟨D.B,min 1 a * D.a,min D.η η,D.c,D.two,by positivity,hv.trans_lt D.half,
    by positivity,D.rate,D.stretch⟩,rfl,gr,hg,hh,full_bands Y T hs hp hr,?_⟩
  intro ε hε
  have hl : Tendsto (fun n : ℕ ↦ exp (-D.a*n)) atTop (𝓝 0) := by
    simp_rw [mul_comm (-D.a),exp_nat_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (neg_neg_of_pos D.frac))
  filter_upwards [hs,sparse_prefix Y T ha,hl.eventually (gt_mem_nhds hε)] with n hn hy hz t ht
  have hj := (hn 0 hy).2 rfl t ⟨hz.le.trans ht.1,ht.2.trans (sub_le_sub_left hz.le _)⟩
  exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hv (by positivity)) hj).trans_le
    (Nat.cast_le.mpr (inc_hits _ _ _ (min_le_left _ _) le_rfl))

end Islands

end PMix.Fixed
