module

public import PCoeff.HazardCharge
public import PMix.RawPrefix

/-! # A reverse inequality for the two continuation branches -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


def inward (e : Arrow (Fin k)) (E : Set (Fin k → ℝ)) :=
  {y : Fin k → ℝ | e.matrix ℝ *ᵥ y ∈ E}

theorem branch_le (he : Step p e q) (hx : Tall x) (E : Set (Fin k → ℝ)) :
    weight x (E ∩ raw [e]) ≤
      odds e.winner e.loser x * weight (gain e.winner e.loser x) (inward e E) := by
  let A := e.matrix ℝ
  let G := cap (gain e.winner e.loser x) ∩ inward e E
  have hd : A.det = 1 := det_transvection_of_ne _ _ he.1 (1 : ℝ)
  have hs : cap x ∩ (E ∩ raw [e]) ⊆
      Matrix.toLin' A '' G := by
    rintro _ ⟨hx',hy,y,hm,rfl⟩
    simp only [product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hx' hy ⊢
    refine ⟨y,⟨⟨hm,?_⟩,hy⟩,rfl⟩
    have h := hx'.2
    rwa [Matrix.dotProduct_mulVec,gain_matrix] at h
  have hv : volume _ ≤ volume _ := measure_mono hs
  rw [Measure.addHaar_image_linearMap,LinearMap.det_toLin',hd,abs_one,ENNReal.ofReal_one,
    one_mul] at hv
  rw [weight,weight,← mul_assoc,hx.odds_prod]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ((hx.after_gain _ _).cut_finite _) hv)
    hx.prod_pos.le

end Hazard
end Prism
end PMix.Fixed
