module

public import PCoeff.Tail
public import PCoeff.Data

/-! # Transporting exponential decay to a nearby pressure exponent -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}


variable {j : ℕ} {r C : ℝ}

theorem carry (hp : p ∈ Icc G.a G.b) (hh : (G.b-G.a)/2 ≤ p-G.a)
    (hr : 0 < r) (hC : 0 ≤ C) (E : Set (Word ι (2*j+1)))
    (he : G.mass E G.b ≤ C*r^j) :
    G.mass E p ≤ (C*exp ((G.b-p)*G.cap)+1) *
      (max (r*exp (2*((G.b-p)*G.cap))) (exp (-1)))^j := by
  let t := (G.b-p)*G.cap
  have ha : exp ((G.b-p)*(G.cap*((2*j+1:ℕ):ℝ))) = exp t * (exp (2*t))^j := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    unfold t
    push_cast
    ring_nf
  have hb : exp (-((2*j+1:ℕ):ℝ)) ≤ exp (-1)^j := by
    rw [← Real.exp_nat_mul,exp_le_exp]
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  refine (G.fast_part hp hh E).trans ?_
  rw [ha,add_mul,one_mul]
  refine add_le_add ?_ (hb.trans (pow_le_pow_left₀ (exp_pos _).le (le_max_right _ _) _))
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ exp t * exp (2*t)^j)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hr (exp_pos _)).le (le_max_left _ _) _) (by positivity))
  rw [mul_pow]
  unfold t
  exact le_of_eq (by ring)

end Gauge
end Pressure
end PMix.Fixed
