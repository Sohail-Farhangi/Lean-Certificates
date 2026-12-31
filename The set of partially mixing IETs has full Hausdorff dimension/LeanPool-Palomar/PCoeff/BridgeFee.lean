module

public import PCoeff.BridgeSkew

/-! # An exact expression for the corrected two-sided charge in word counts -/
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


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}


theorem skew_fee (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 < d)
    (hi : Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] a))
    (hj : Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] b))
    (ha : follows p x P a (a-d)) (hb : follows p x W b (b-d))
    (hu : follows p x U a b) (hm : U.length = m+1)
    (h : U ++ W = P ++ V) (hv : Suspend.height p (vector W - vector P) = 0) :
    skewSum p V - skewSum p U =
      2*levy (p.iet x) P.length W.length m a b d +
        adjustment (p.iet x) P.length W.length a b d + ((W.length:ℝ)-P.length) := by
  have ha' : Run p x (vector P) P.length d a := ⟨P,ha,rfl,rfl⟩
  have hb' : Run p x (vector W) W.length d b := ⟨W,hb,rfl,rfl⟩
  have he := visits_eq hp hx hb' hu
  rw [hm] at he
  rw [skew_bridge hp h hv,levy,adjustment,delta]
  linarith only [he,identity hp hx hd hi ha,identity hp hx hd hj hb,
    self hp hx ha',self hp hx hb']

end Loft
end Relay
end RankBand
end PMix.Fixed
