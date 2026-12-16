module
public import Katznelson.RouteRare
public import Katznelson.RouteInterval

/-! On an aligned block, the mask at i is fixed and only the structural digit is averaged. The estimate holds uniformly over later ranks and over both signs of the block index. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} (P : Plan S) {A : Fleet}

namespace Layout
variable (F : Layout A) (h : Ready A) (n : ℕ) (z : Digits)

open Limit

def alarm (i : ℕ) (u : ℤ) : ℝ :=
  if (F.view P h n (F.deck.digits A u)).bad i then 1 else 0

theorem aligned_high (i : ℕ) (b : ℤ) :
    block (F.deck.endAt A i) (alarm P F h n i) (F.deck.endAt A i * b) ≤
      dust i * F.deck.endAt A i := by
  let d := F.deck.splitAt A i
  let l := F.deck.endAt A i
  have hd : 0 < d := Nat.mul_pos (F.deck.pos A i) (v_pos i)
  have hl : 0 < l := Nat.mul_pos hd (q_pos A i)
  let u := (l:ℤ)*b
  let y := F.masks h n (F.deck.digits A u) i
  let f : ℤ → ℝ := fun k => lit i ((h.dial i).read k).1 y
  have eq : block l (alarm P F h n i) u = block l (fun a => f (raw d (Q A i) a)) u := by
    apply sum_congr rfl
    intro j hj
    have hw : ((j:ℤ)+u)/(l:ℤ) = u/(l:ℤ) := by
      have := mem_range.mp hj
      unfold u
      rw [Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega)
        (by omega),zero_add,Int.mul_ediv_cancel_left _ (by omega)]
    have hg := F.block_mask h n (i:=i) hw
    simp only [alarm,view,scene,hg]
    rfl
  rw [eq,show l = Q A i*d from Nat.mul_comm d _,digit_sum hd u f,← mul_sum]
  have he := mul_le_mul_of_nonneg_left (sparse_digit h i y) (Nat.cast_nonneg d : 0 ≤ (d:ℝ))
  refine he.trans ?_
  change _ ≤ dust i * ((l:ℕ):ℝ)
  rw [show l = d*Q A i from rfl,Nat.cast_mul]
  exact le_of_eq (by ring)

end Layout

end Katznelson.Routing
end
