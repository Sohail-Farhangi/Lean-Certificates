module

public import PCoeff.TileBounds
public import PCoeff.TileCover

/-! # Pressure of any family controlled by the covering volume -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)


theorem pressureBound (E : Set (Block r A J n)) (s : Set (Space k))
    (hs : ∀ w ∈ E, tile w ⊆ s) :
    (gauge C M).mass E k ≤ (coneNormal C.br.base).real s := by
  classical
  let G := gauge C M
  have : IsFiniteMeasure (coneNormal C.br.base) := coneNormal_finite C.base_pos
  have ht : (k:ℝ) ∈ Icc G.a G.b := right_mem_Icc.mpr G.ab.le
  refine le_of_tendsto (G.sums ht E).hasSum (Eventually.of_forall fun F ↦ ?_)
  have he : ∑ w ∈ F, G.term E k w = ∑ w ∈ F.filter (· ∈ E), G.wt k w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h : w ∈ E <;> simp [Gauge.term,h]
  rw [he]
  have h₁ : (⋃ w ∈ F.filter (· ∈ E), tile w) ⊆ s := Set.iUnion₂_subset
    fun w hw ↦ hs w (Finset.mem_filter.mp hw).2
  refine le_trans ?_ (measureReal_mono h₁)
  rw [measureReal_biUnion_finset (fun _ _ _ _ h ↦ C.disjoint _ h) (fun w _ ↦ C.meas w)]
  exact Finset.sum_le_sum fun w _ ↦ tile_lower C M w

theorem pressureCeiling (n : ℕ) :
    (gauge C M).mass (Set.univ : Set (Block r A J n)) k ≤ 1 := by
  rw [← coneNormal_base C.base_pos]
  exact pressureBound C M _ _ fun w _ ↦ C.contained w

end Return

end PMix.Fixed
