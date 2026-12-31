module

public import PCoeff.TileUpper
public import PCoeff.TileCover

/-! # Lower bound on the full partition sum independent of the depth -/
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


theorem pressureFloor (H : C.br.LinearBranches returnMatrix δ) (n : ℕ) :
    (1/2) / (1+δ⁻¹ ^ k) < (gauge C M).mass (Set.univ : Set (Block r A J n)) k := by
  let G := gauge C M
  have hδ := H.positive
  have ht : (k:ℝ) ∈ Icc G.a G.b := right_mem_Icc.mpr G.ab.le
  have : Countable (Block r A J n) := countable_words G n
  obtain ⟨F,_,_,hb⟩ := finite_volume_selection (fun w : Block r A J n ↦ tile w)
    (coneNormal_base C.base_pos) (fun w ↦ C.contained w) (C.cover n)
    ∅ (by simp) (by norm_num : (1/2:ℝ) < 1)
  rw [div_lt_iff₀' (by positivity)]
  refine hb.trans_le ?_
  have hf := (G.all_summable ht n).sum_le_tsum F (fun w _ ↦ (G.wt_pos k w).le)
  simp only [Gauge.mass,Gauge.term,Set.indicator_univ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ ↦ tile_upper C M H w

end Return

end PMix.Fixed
