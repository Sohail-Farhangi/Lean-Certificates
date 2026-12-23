module
public import Witness.Weights
/-! Sampling gives the probabilities needed in (1.4), uniformly over lags. -/
@[expose] public section
noncomputable section
namespace Witness.Tower
open Finset Random Filter
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {C : Clock X} {T : ℕ → Tile} {B : Plan C}
    {ε : ℕ → ℝ} {η : ℝ}

def Irregular (B : Plan C) (T : ℕ → Tile) (ε : ℕ → ℝ) : Prop :=
  ∀ j, ∀ d, 0 < d → d ≤ C.radix j / 2 + 1 →
    Typical (B.E j) (C.radix j) d (min (ε j) (1/128)) (indices (C.radix j) d) ∧
    Aligned (B.E j) (T j) (C.radix j) d

theorem Irregular.side (h : Irregular B T ε) (hs : SpaceRoom C T ε η)
    (z : ZZ) (a b : Bool) (hz : ∀ (i j : ℕ), i ≤ 1 → j ≤ 1 →
      (Multiplicative.ofAdd ((j : ℤ)-i) = z ↔ i = a.toNat ∧ j = b.toNat))
    (hab : prob a * prob b = 3/16) : B.Frequency T z (3/16) := by
  have hl := hs.places.budget.sum.tendsto_atTop_zero
  refine Metric.tendsto_nhds.mpr fun δ hd => blocks_iff.mpr ?_
  filter_upwards [hl.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)),
    hl.eventually (gt_mem_nhds (show (0 : ℝ) < δ/3 by positivity))] with j hj hj'
  intro d hd'
  let r := C.radix j
  obtain ⟨hp,hu⟩ := (T j).small d hd'
  have hw : (d : ℝ)+1 < ε j * r :=
    lt_of_le_of_lt (by exact_mod_cast hu) (hs.places.room j)
  have hle : d ≤ r/2+1 := by
    have hn : (2 : ℝ)*d ≤ r := by
      linarith [mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg (α := ℝ) r)]
    have : 2*d ≤ r := by exact_mod_cast hn
    omega
  have he := (h j d hp hle).1 a b
  have eq : pairs (B.E j) d (indices r d) a b = B.cells z (j,d) ∩ indices r d := by
    ext i
    have h1 := hz _ _ ((B.E j).small i) ((B.E j).small (i+d))
    rw [mem_inter,Plan.cells,mem_filter,mem_range,pairs,mem_filter,indices,mem_Ico]
    change _ ↔ (i < r ∧ (B.E j).error i d = z) ∧ _
    rw [Offsets.error,h1]
    omega

  rw [hab,eq] at he
  rw [Real.dist_eq]
  exact lt_trans (Plan.fraction (C.radix_pos j) hw.le (filter_subset _ _) he)
    (by linarith [min_le_left (ε j) (1/128)])

theorem Irregular.balanced (h : Irregular B T ε) (hs : SpaceRoom C T ε η) :
    B.Balanced T := by
  have hp : B.Frequency T step (3/16) := h.side hs step false true (by
    intro i j hi hj
    change (Multiplicative.ofAdd _ = Multiplicative.ofAdd (1 : ℤ) ↔ i=0 ∧ j=1)
    rw [Multiplicative.ofAdd.injective.eq_iff]; omega) (by norm_num [prob])
  have hm : B.Frequency T step⁻¹ (3/16) := h.side hs step⁻¹ true false (by
    intro i j hi hj
    change (Multiplicative.ofAdd _ = Multiplicative.ofAdd (-1 : ℤ) ↔ i=1 ∧ j=0)
    rw [Multiplicative.ofAdd.injective.eq_iff]; omega) (by norm_num [prob])
  refine ⟨?_,hp,hm⟩
  unfold Plan.Frequency at *
  rw [show (5/8 : ℝ) = 1-3/16-3/16 by norm_num]
  apply ((tendsto_const_nhds.sub hp).sub hm).congr'
  refine .of_forall fun p => ?_
  dsimp only
  linarith [B.weight_sum p]
end Witness.Tower
