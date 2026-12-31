module

public import PCoeff.EarlyGates

/-! # A geometric bound on the number of stopping paths -/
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

variable {A J v w : List (Arrow (Fin k))} {ρ : ℝ}


theorem gates_bound (hW : Walk r W r) (hb : 0 ≤ B)
    (S : Finset (List (Arrow (Fin k)))) (hs : (S : Set _) ⊆ gates p r W B) :
    (S.card:ℝ) ≤ B^k := by
  have hu : (∑ v ∈ S, vol (v++W)) ≤ total k := by
    have hm : (∑ v ∈ S, vol (v++W)) =
        volume.real (⋃ v ∈ S, piece (v++W)) := by
      symm
      apply measureReal_biUnion_finset
      · intro v hv w hw he
        exact (gates_sep hW (hs hv) (hs hw) he).mono Set.inter_subset_right Set.inter_subset_right
      · intro v hv
        exact (cap_meas k).inter ((hs hv).1.append hW).raw_open.measurableSet
      exact fun _ _ ↦ (tall_one k).cut_finite _
    rw [hm]
    exact measureReal_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
      (tall_one k).cap_finite
  apply le_of_mul_le_mul_right _ (total_pos k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (pow_nonneg hb k))
  rw [Finset.mul_sum,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  rw [← piece_formula ((hs hv).1.append hW)]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  simpa only [prod_const,card_univ,Fintype.card_fin] using Finset.prod_le_prod₀
    (s:=Finset.univ) (fun i _ ↦ ((final_tall (tall_one _) (v++W)).pos i).le)
    (fun i _ ↦ (hs hv).2.1 i)

theorem gates_finite (hW : Walk r W r) (hb : 0 ≤ B) :
    (gates p r W B).Finite := by
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_gt (B^k)
  obtain ⟨S,hs,he⟩ := Set.Infinite.exists_subset_card_eq h n
  exact hn.not_ge (he ▸ gates_bound hW hb S hs)

end Speed

end PMix.Fixed
