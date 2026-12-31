module

public import PMix.HeightCap

/-! # Two complementary width branches

The separating hyperplane is measurable. Thus the superharmonic inequality
for outer volumes needs no auxiliary measurability hypotheses on the tails.
-/
@[expose] public section
noncomputable section
open Matrix Finset MeasureTheory Set
open scoped Matrix ENNReal
namespace PMix.Rauzy

variable {k : ℕ} {x y : Fin k → ℝ} {s t u : Set (Fin k → ℝ)}
  {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}

def Pulls (e : Arrow (Fin k)) (s t : Set (Fin k → ℝ)) : Prop :=
  ∀ y ∈ s, (∀ i, 0 < y i) → e.matrix ℝ *ᵥ y ∈ t

theorem Step.pull_weight (he : Step p e q) (hx : Tall x) (h : Pulls e s t) :
    odds e.winner e.loser x * weight (gain e.winner e.loser x) s ≤ weight x t := by
  let A := e.matrix ℝ
  have hd : A.det = 1 := det_transvection_of_ne _ _ he.1 (1 : ℝ)
  let v := cap (gain e.winner e.loser x) ∩ s
  have hs : Matrix.toLin' A '' v ⊆ cap x ∩ t := by
    rintro _ ⟨z,⟨hz,hm⟩,rfl⟩
    refine ⟨⟨e.mul_positive hz.1,?_⟩,h _ hm hz.1⟩
    unfold A
    rw [toLin'_apply,Matrix.dotProduct_mulVec,gain_matrix]
    exact hz.2
  have hv := measureReal_mono hs (hx.cut_finite t)
  rw [measureReal_def,Measure.addHaar_image_linearMap,LinearMap.det_toLin',hd,
    abs_one,ENNReal.ofReal_one,one_mul] at hv
  rw [weight,weight,← mul_assoc,hx.odds_prod]
  exact mul_le_mul_of_nonneg_left hv hx.prod_pos.le

theorem Step.split_weight (he : Step p e q) (hf : Step p f r)
    (hw : f.winner = e.loser) (hl : f.loser = e.winner)
    (hx : Tall x) (h : Pulls e s u) (h' : Pulls f t u) :
    odds e.winner e.loser x * weight (gain e.winner e.loser x) s +
    odds f.winner f.loser x * weight (gain f.winner f.loser x) t ≤ weight x u := by
  let B := {z : Fin k → ℝ | z e.loser < z e.winner}
  have hm : MeasurableSet B := measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  have he' : Pulls e s (u ∩ B) := by
    intro z hz hpos
    exact ⟨h _ hz hpos,(he.width_iff.mpr ⟨hpos,rfl⟩).2.1⟩
  have hf' : Pulls f t (u \ B) := by
    intro z hz hpos
    have hw' := ((hf.width_iff (y := z)).mpr ⟨hpos,rfl⟩).2.1
    rw [hw,hl] at hw'
    exact ⟨h' _ hz hpos,hw'.not_gt⟩
  apply (add_le_add (he.pull_weight hx he') (hf.pull_weight hx hf')).trans_eq
  rw [weight,weight,weight,← mul_add,← Set.inter_assoc,← Set.inter_sdiff_assoc,
    measureReal_inter_add_sdiff hm (hx.cut_finite u)]

end PMix.Rauzy
