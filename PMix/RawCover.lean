module

public import PMix.Bonus

/-! # Every prescribed labelled loop is visited at almost every width

The proof is internal: the distortion of a one-step width cone is exact;
the large-label induction is combinatorial. The final argument takes
the infimum over *all* heights, not just those occurring along one orbit.
-/
@[expose] public section
noncomputable section
open Matrix MeasureTheory Set
open scoped Matrix ENNReal
namespace PMix.Rauzy

variable {k : ℕ} [NeZero k] {N : ℕ} {x : Fin k → ℝ}
  {p r : Rows (Fin k)} {W : List (Arrow (Fin k))}

theorem tall_one (k : ℕ) : Tall (1 : Fin k → ℝ) := fun _ ↦ le_rfl

theorem Arena.full_weight (H : Arena r N) (h : Walk r W r) (hp : Reach r p)
    (hx : Tall x) : weight x (seen r W p) = volume.real (cap (1 : Fin k → ℝ)) := by
  let U : Set ℝ := {z | ∃ p, Reach r p ∧ ∃ x, Tall x ∧ weight x (seen r W p) = z}
  have hn : U.Nonempty := ⟨_,_,hp,_,hx,rfl⟩
  have hb : BddBelow U := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,hy,rfl⟩
    exact hy.weight_nonneg _
  have hm : FloorAt r W (sInf U) :=
    fun _ hq _ hy ↦ csInf_le hb ⟨_,hq,_,hy,rfl⟩
  refine le_antisymm (hx.weight_le _) ?_
  by_contra! hlt
  obtain ⟨ε,hε,hg⟩ := hm.score.uniform H (hm.base H.valid
    ((hm p hp x hx).trans_lt hlt) h)
  have hbad : ε + sInf U ≤ sInf U := by
    refine le_csInf hn ?_
    rintro _ ⟨_,hq,_,hy,rfl⟩
    exact le_sub_iff_add_le.mp (hg _ hq _ hy)
  exact (lt_add_of_pos_left _ hε).not_ge hbad

theorem Arena.full_raw (H : Arena r N) (h : Walk r W r) (hp : Reach r p)
    (hx : Tall x) : volume (cap x \ seen r W p) = 0 := by
  have eq := (H.full_weight h hp hx).trans hx.weight_total.symm
  rw [weight,weight,inter_univ] at eq
  have he := mul_left_cancel₀ hx.prod_pos.ne' eq
  have hv := measureReal_inter_add_sdiff (h.seen_open p).measurableSet hx.cap_finite
  apply (measureReal_eq_zero_iff (measure_ne_top_of_subset sdiff_subset hx.cap_finite)).mp
  exact add_left_cancel (hv.trans (by rw [he,add_zero]))

end PMix.Rauzy
