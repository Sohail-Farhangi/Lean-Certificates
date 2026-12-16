module
public import Katznelson.CutBlock

/-! Exact low digit statistics by tiling one period; no independence assumptions on the colored limit. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

def raw (d v : ℕ) (x : ℤ) := (x / (d:ℤ)) % (v:ℤ)

theorem periodic (d v : ℕ) (hd : 0 < d) (z : ℤ) :
    raw d v ((↑(v*d):ℤ)+z) = raw d v z := by
  rw [raw,raw,Nat.cast_mul,add_comm,Int.add_mul_ediv_right _ _ (by omega),
    Int.add_emod_right]

theorem at_tile {m v d j : ℕ} (hd : 0 < d) (hm : m < v) (hj : j < d) :
    raw d v (j+(m:ℤ)*d) = m := by
  rw [raw,Int.add_mul_ediv_right _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add,Int.emod_eq_of_lt (by omega) (by omega)]

theorem digit_sum {d v : ℕ} (hd : 0 < d) (a : ℤ) (f : ℤ → ℝ) :
    block (v*d) (fun z => f (raw d v z)) a =
      ∑ j ∈ Finset.range v, (d:ℝ) * f j := by
  rw [starts (v*d) (fun z => f (raw d v z)) (fun x => congrArg f (periodic d v hd x)),tile]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [block,add_zero]
  rw [Finset.sum_congr rfl (g:=fun _ => f j)
    (fun i hi => congrArg f (at_tile hd (Finset.mem_range.mp hj) (Finset.mem_range.mp hi)))]
  simp

theorem digit_hit {d v : ℕ} (hd : 0 < d) (a b : ℤ) :
    block (v*d) (fun z => if raw d v z = b then 1 else 0) a ≤ d := by
  rw [digit_sum (v:=v) hd a (fun i => if i = b then 1 else 0)]
  by_cases hb : 0 ≤ b
  · rw [← Int.toNat_of_nonneg hb]
    simp only [Int.natCast_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  simp [show ∀ i : ℕ, (i:ℤ) ≠ b from fun i => by omega]

variable {V : ℕ → ℕ} {u : ℕ → Stream V}

theorem uniform {i d : ℕ} (hd : 0 < d) (hv : 0 < V i)
    (h : ∀ᶠ n in atTop, ∀ a : ℤ, digit i (move V a (u n)) = raw d (V i) a) (b : ℤ) :
    Frequency (move V) u {x | digit i x = b} (V i : ℝ≥0∞)⁻¹ := by
  refine ⟨V i*d,by positivity,?_⟩
  filter_upwards [h] with n hn
  intro a
  simp only [← (move V).add,Set.indicator,mem_ofPred_eq,hn,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,Nat.cast_mul]
  rw [inv_mul_cancel_left₀ (by positivity : (V i : ℝ) ≠ 0)]
  exact digit_hit hd a b

end Katznelson.Limit
end
