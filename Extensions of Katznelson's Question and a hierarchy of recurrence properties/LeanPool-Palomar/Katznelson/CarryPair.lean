module
public import Katznelson.CarryJump

/-! No cancellation at the two low scales, regardless of the order or relative signs of the two changes. -/
@[expose] public section
noncomputable section
namespace Katznelson.Carry
open Finset

theorem no_cover (a b c : Gauge) (e : a+b+c = 0) (h : (ink b).card ≤ 1)
    (hc : (ink c).card ≤ 4) : (ink a).card < 10 := by
  have ha : a = -(b+c) := eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])
  have hn : ink (-(b+c)) = ink (b+c) := by ext i; simp only [mem_ink,Pi.neg_apply,neg_ne_zero]
  rw [ha,hn]
  exact (ink_triangle b c).trans_lt (by omega)

theorem solo {x : Jump} {C : ℤ} (hc : 0 < C) (hs : 1000*C ≤ x.q)
    (hp : 20*C < |x.e|) (c : Gauge) (hz : (ink c).card ≤ 4)
    (he : x.delta C+c = 0) : x.carry = 0 :=
  x.broad hc hs hp (no_cover _ 0 c (by simpa using he) (by simp [ink]) hz)

structure Address where
  move : Jump
  lo : ℤ
  hi : ℤ
  positive : 0 < lo
  gap : 10*lo ≤ hi
  huge : 1000*hi ≤ move.q

def Address.light (x : Address) := 20*x.lo < |x.move.e| ∧ |x.move.e| ≤ x.hi
def Address.heavy (x : Address) := 20*x.hi < |x.move.e|

theorem Address.pos (x : Address) : 0 < x.hi := by
  have := x.positive
  have := x.gap
  omega

theorem low_pair (x y : Address) (hx : x.light) (hy : y.heavy) (s t : Gauge)
    (hs : (ink s).card ≤ 4) (ht : (ink t).card ≤ 4)
    (es : x.move.delta x.lo + y.move.delta y.lo + s = 0)
    (et : x.move.delta x.hi + y.move.delta y.hi + t = 0) :
    x.move.carry = 0 ∧ y.move.carry = 0 := by
  have h := no_cover (y.move.delta y.hi) (x.move.delta x.hi) t
    (by rwa [add_comm _ (x.move.delta _)]) (x.move.small_jump x.pos x.huge hx.2) ht
  have ey := y.move.broad y.pos y.huge hy h
  obtain ⟨a,b,c,d⟩ := y.move.clean y.pos y.huge hy h
  have il : (ink (y.move.delta y.lo)).card ≤ 1 := by
    have := y.huge
    have := y.pos
    refine interior (by rw [y.move.straight ey]; exact y.move.size) (by omega) ?_ ?_
    · intro i
      have := (widths y.positive.le i).2.trans y.gap
      unfold strip
      omega
    intro i
    have := (widths y.positive.le i).2.trans y.gap
    unfold strip
    omega
  have := x.gap
  have := x.huge
  have := x.positive
  exact ⟨x.move.broad x.positive (by omega) hx.1 (no_cover _ _ _ es il hs),ey⟩

end Katznelson.Carry
end
