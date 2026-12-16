module
public import Katznelson.RouteUniform
public import Katznelson.RouteTail

/-! Uniform conditional estimate on the high address for every fixed mask vector. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {A : Fleet} (h : Ready A)

def lit (i : ℕ) (x : (A i).C.X) (y : (A i).C.MasksAt) : ℝ :=
  if (A i).C.bad x y then 1 else 0

theorem sparse_high (i : ℕ) (y : (A i).C.MasksAt) :
    ∑ x, lit i x y ≤ dust i * Fintype.card (A i).C.X := by
  unfold lit
  rw [sum_boole]
  apply le_of_lt
  apply (A i).rare y
  intro x hx
  have hb : Bad ((A i).C.board x y) := (light_iff _).mp (mem_filter.mp hx).2
  let j := slot (le_refl i)
  let k : Fin (bands i j) := ⟨0,NeZero.pos (q i)⟩
  exact ⟨⟨j,k⟩,(hb j k).trans (by norm_num)⟩

theorem sparse_digit (i : ℕ) (y : (A i).C.MasksAt) :
    ∑ v ∈ range (Q A i), lit i ((h.dial i).read v).1 y ≤ dust i * Q A i := by
  let f (p : Packet A i) := lit i p.1 y
  apply le_trans ((h.dial i).sum f).le
  have hf : ∑ p, f p = ∑ x : (A i).C.X, (Fintype.card (Prior A i):ℝ) * lit i x y := by
    rw [Fintype.sum_prod_type]
    simp [f]
  rw [hf,← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sparse_high i y)
    (Nat.cast_nonneg _)) (by positivity)) ?_
  rw [Q,Dial.width,Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  push_cast
  exact le_of_eq (by ring)

theorem rate (i : ℕ) : 2*dust i ≤ (testWeight i).toReal := by
  rw [dust,testWeight,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,inv_pow,
    pow_add]
  field_simp
  norm_num

end Katznelson.Routing
end
