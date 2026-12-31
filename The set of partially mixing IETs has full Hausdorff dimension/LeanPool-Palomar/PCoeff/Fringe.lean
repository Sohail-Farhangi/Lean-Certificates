module

public import PCoeff.ConeFaces

/-! # Quantitative neighbourhood of the missed marker locus -/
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

open Radial Radial.Upper Metric
variable {b t : ℝ}


def fringe (p r : Rows (Fin k)) (W : List (Arrow (Fin k))) (b : ℝ) :=
  {x ∈ cap (1:Fin k → ℝ) | ∃ y ∉ seen r W p, ‖x-y‖ ≤ b}

theorem fringe_finite (p r : Rows (Fin k)) (W : List (Arrow (Fin k))) (b : ℝ) :
    volume (fringe p r W b) ≠ ∞ :=
  measure_ne_top_of_subset (fun _ h ↦ h.1) (tall_one k).cap_finite

theorem fringe_bound (hW : Walk r W r) (hp : Reach r p)
    (hd : Decay r W D ρ) (n : ℕ) (hB : D^n ≤ B) (hb : 0 < b) :
    volume.real (fringe p r W b) ≤ ρ^n*(total k + 1) + B^k * (k*(4^k*b)) := by
  classical
  have hd' := zero_lt_one.trans hd.growth
  have hB' := (pow_pos hd' n).le.trans hB
  let S := (gates_finite (p:=p) hW hB').toFinset
  have he : (S : Set _) = gates p r W B := Set.Finite.coe_toFinset _
  let U := ⋃ v ∈ S, edge (v++W) b
  let V := cap (1:Fin k → ℝ) \ visible r W B p 1
  have hk : fringe p r W b ⊆ V ∪ U := by
    rintro x ⟨hx,y,hy,hh⟩
    by_cases hu : x ∈ visible r W B p 1
    · obtain ⟨v,hv,ht⟩ := gate_exists hW hu
      exact Or.inr (mem_iUnion₂.mpr ⟨v,show v ∈ (S:Set _) by rwa [he],
        edge_mem (hv.1.append hW) ⟨hx,ht⟩ (fun ha ↦ hy (mem_seen.mpr ⟨v,hv.1,ha⟩)) hh⟩)
    exact Or.inl ⟨hx,hu⟩
  have hu : U ⊆ closedBall 0 1 := Set.iUnion₂_subset fun _ _ ↦ edge_sub _ _
  have hv : V ⊆ closedBall 0 1 := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact cap_norm hx.1
  refine (measureReal_mono hk (measure_ne_top_of_subset (Set.union_subset hv hu)
    measure_closedBall_lt_top.ne)).trans ((measureReal_union_le _ _).trans (add_le_add
      (hd.tail hW hp n hB) ?_))
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (s:=S) (fun v _ ↦ edge_bound (v++W) hb)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (gates_bound hW hB' S he.subset) (by positivity)

end Speed

end PMix.Fixed
