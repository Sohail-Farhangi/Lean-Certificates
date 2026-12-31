module

public import PCoeff.FractionScore

/-! # Guaranteed gain along a prescribed path, relative to a floor -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}


theorem bonus (hr : r.Valid) (h : Walk p l q) (hp : Reach r p)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ D : ℝ in atTop, ∀ B m M, m < total k → 0 < M →
      Floor r W B m (D*M) → ∀ x, Tall x →
      Large Finset.univ x M → (∀ i, x i ≤ K*M) →
      ε*(total k - m) ≤ weight x (visible r W B p x ∪ raw l) - m := by
  induction h generalizing K with
  | nil =>
    refine ⟨1,zero_lt_one,.of_forall ?_⟩
    intro _ _ _ _ _ _ _ x hx _ _
    rw [weight_covered hx Set.subset_union_right,one_mul]
    exact le_rfl
  | @cons p t q e l he _ ih =>
    have hK' := zero_lt_one.trans_le hK
    obtain ⟨δ,hδ,hg⟩ := ih (hp.step he) (2*K) (by linarith)
    refine ⟨(2*K)⁻¹*δ,by positivity,?_⟩
    filter_upwards [hg,eventually_ge_atTop (2*K)] with D hD hd B m M hm hM F x hx hL hb
    obtain ⟨f,s,hf,hw,hl⟩ := he.ends.swap.move (hp.valid hr) he.1.symm
    have hδ' := hD B m M hm hM F _ (hx.after_gain e.winner e.loser)
      (hL.gain hx _ _) (room hb hM hK le_rfl _ _)
    have h0 := sub_nonneg.mpr (F _ (hp.step hf) _ (hx.after_gain f.winner f.loser)
      (room hb hM hK hd _ _))
    have h' : Pulls f (visible r W B s (gain f.winner f.loser x))
        (visible r W B p x ∪ raw (e::l)) :=
      fun _ hv hpos ↦ Or.inl (into_visible hf _ hv hpos)
    have hsplit := he.split_weight hf hw hl hx (or_into (l:=l) he) h'
    rw [mul_assoc]
    exact (mul_le_mul (hx.odds_lower hK' hb _ (hL e.loser (mem_univ _))) hδ'
      (mul_nonneg hδ.le (sub_nonneg.mpr hm.le)) (hx.odds_pos _ _).le).trans
      ((le_add_of_nonneg_right (mul_nonneg (hx.odds_pos _ _).le h0)).trans
        (hx.less_floor hw hl hsplit))

end Speed

end PMix.Fixed
