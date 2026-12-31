module

public import PCoeff.RelayObstacle
public import PCoeff.RelayTime
public import PCoeff.RelayPay

/-! # Charging one unit between successive successful starts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


theorem jump (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < height p z i) (hd : 0 < d) (h₀ : a ∈ base x)
    (ha : Run p x f n d a) (hb : Run p x g l d b) (he : Run p x v o d e)
    (hf : p.jump f = p.jump v) (hg : p.jump g = p.jump v)
    (hh : height p z ⬝ᵥ f = height p z ⬝ᵥ g) (hm : (p.iet x)^[m+1] a = b)
    (ht : a-d < t) (hu : t ≤ a) (hc : rank (p.iet x) n a t = rank (p.iet x) l b t) :
    delta (p.iet x) l o b e b + 1 ≤
      delta (p.iet x) n o a e a + pay (p.iet x) e d a (m+1) := by
  by_contra! h
  have hl := later hp hx hz h₀ ha hb hh hm
  refine obstacle ha.endpt hm hl (next_inj (orbit_inj hp hx hi hz h₀)) ht hu hc ?_
  intro i hil
  let y := (p.iet x)^[i+1] a
  have hy : y ∈ base x := (orbit_word hp hx h₀ (i+1)).choose_spec.2.2
  have hy' : (p.iet x)^[m-i-1+1] y = b := by
    unfold y
    rw [← Function.iterate_add_apply,show m-i-1+1+(i+1) = m+1 by omega,hm]
  have h₁ := through hp hx h₀ ha he hf hd.le i
  have h₂ := through hp hx hy hb he hg hd.le (m-i-1)
  rw [hy',band_on (sub_lt_self _ hd) le_rfl] at h₂
  have h₃ := pay_add (p.iet x) e d a (i+1) (m-i-1+1)
  rw [show i+1+(m-i-1+1) = m+1 by omega] at h₃
  unfold delta at h₁ h₂ h
  unfold y at h₂
  linarith only [h,h₁,h₂,h₃]

end Relay
end RankBand
end PMix.Fixed
