module

public import PCoeff.Vanish
public import PCoeff.SmallSignal

/-! # The universal deletion bound at fixed cost -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure Real Rare
namespace Section
variable {S : Section k} {χ κ t B V : ℝ}



theorem cost (S : Section k) [MeasurableSpace S.states]
    {μ : Measure S.states} [IsProbabilityMeasure μ] (V : Volumes μ S.gauge S.tests)
    (J : Set (Word S.alphabet 1)) (hm : ∀ i, MeasurableSet (deleted (S.tests u) J i))
    (hu : u ∈ Ioo 0 1) (hd : κ ≤ S.gauge.mass J S.gauge.b / scale k u)
    (hs : ∀ n, (S.tests u).safe n ⊆ keep J n) (hκ : 0 < κ) (hB : 0 < B) :
    S.gauge.Z (S.tests u).safe S.gauge.b (spanLength k B u) ≤
      (V.hi*V.hi)/(B*(V.lo*κ)) := by
  let n := spanLength k B u
  refine (S.gauge.mass_subset (right_mem_Icc.mpr S.gauge.ab.le) (hs n)).trans ?_
  have hb := V.above u n 0 (keep J n)
  rw [kept] at hb
  refine hb.trans ?_
  have hc := V.charge u J hm n
  have hq := scale_pos k hu
  have hn : B ≤ n * scale k u := by
    rw [show n = ⌊B/scale k u⌋₊+1 from rfl,Nat.cast_add,Nat.cast_one]
    exact ((div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)).le
  have hD : B*(V.lo*κ) ≤ n*(V.lo*S.gauge.mass J S.gauge.b) := by
    refine (mul_le_mul_of_nonneg_right hn (mul_pos V.pos hκ).le).trans ?_
    rw [mul_assoc, mul_comm (scale _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hq).mp hd) V.pos.le) (Nat.cast_nonneg _)
  rw [le_div_iff₀ (mul_pos hB (mul_pos V.pos hκ)),mul_comm (_ * _) (B * _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hD measureReal_nonneg).trans hc) V.pos'.le

end Section
end PMix.Fixed
