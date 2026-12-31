module

public import PCoeff.TiltScale
public import PCoeff.FiberMass
public import PCoeff.DiscreteFace

/-! # Near-full ball exponents for tilted cylinder laws -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type*} [Fintype ι] {P : Law ι} {G : Gauge α} {y : ι → Space d}
  {B A L p δ V : ℝ} {j n q : ℕ}


def volumeCharge (G : Gauge α) (p B V : ℝ) := V * exp ((G.b-p)*G.cap*B) + 1

theorem charge_ge (G : Gauge α) (p B : ℝ) (hV : 0 ≤ V) :
    1 ≤ volumeCharge G p B V := le_add_of_nonneg_left (mul_nonneg hV (exp_pos _).le)

theorem cylinder_charge (hT : Tilt G L p)
    (hL : 8*log 2*((d-1:ℕ):ℝ) ≤ L) (hq : L*j ≤ q) (hq' : (q:ℝ) ≤ L*j+B)
    (E : Set (Word α q)) (he : G.mass E G.b ≤ V*rad j^(d-1)) :
    G.mass E p ≤ 2^j * volumeCharge G p B V * rad j^(d-1) := by
  have hx := (G.mass_nn _ _).trans he
  have h₂ : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  refine (G.fast_part hT.mem hT.near E).trans ?_
  refine (add_le_add (mul_le_mul he (discrete_cap hT hq') (exp_pos _).le hx)
    ((discrete_tail hL hq).trans
      (le_mul_of_one_le_left (pow_pos (rad_pos _) _).le h₂))).trans_eq ?_
  unfold volumeCharge
  ring

structure BlockChart (P : Law ι) (y : ι → Space d)
    (G : Gauge α) (p L B V A : ℝ) (j : ℕ) where
  q : ℕ
  enough : L*j ≤ q
  excess : (q:ℝ) ≤ L*j+B
  code : ι → Word α q
  price : ∀ w, P.prob {i | code i = w} ≤ A * G.wt p w
  pack : ∀ x : Space d, G.mass (code '' {i | ‖y i - x‖ ≤ rad j}) G.b ≤ V*rad j^(d-1)

theorem chart_face (hT : Tilt G L p) (hV : 0 ≤ V) (hA : 1 ≤ A)
    (hL : 8*log 2*((d-1:ℕ):ℝ) ≤ L)
    (c : ∀ j < n, Nonempty (BlockChart P y G p L B V A j)) :
    Face P y (rad n) ((2:ℝ)^n * inflate d (A*volumeCharge G p B V)) := by
  refine discrete_face (one_le_mul_of_one_le_of_one_le hA (charge_ge G p B hV)) ?_
  intro j hj x
  obtain ⟨Y⟩ := c j hj
  have ha := zero_le_one.trans hA
  refine (Law.fiber_bound Y.code hT.mem ha Y.price _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (cylinder_charge hT hL Y.enough Y.excess _ (Y.pack x)) ha).trans_eq ?_
  ring

end Radial

end PMix.Fixed
