module

public import PCoeff.FinitePlan

/-! # The layer bound for every admissible cut -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Charts
open Site
variable (A : Charts G d) {D : ι → Site α} {l m : List ι} {n : ℕ}


namespace Plan
variable [DecidableEq ι] [Fintype ι] {A} {N : ℕ} {W B E L : ℝ}
variable (T : Plan A D l N n W B E p L)

include T in
theorem factor {j : ℕ} (hj : j < n) : L*j ≤ L*n := by
  have hh : 0 ≤ log 2 := by linarith [log2_low]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj.le) (le_trans (by positivity) T.time)

def layer (k : Fin N) :
    Layer (sample D) (A.width l) (enlarge A.C W B) A.H A.U (fsize n) (bsize n)
      (E * exp (-p*(n:ℝ)/2)) E n where
  cut := cut D (l.take (k.val+1))
  stop := hit G D (l.take (k.val+1)) n W B
  saved := saved _ _ _ _ _ _
  wt := hit_weight T.price (T.split k).1 T.charge
  y := A.width (l.drop (k.val+1))
  v := A.column (l.drop (k.val+1) ++ l.take (k.val+1))
  sy := A.width_slice _ _
  sv := A.column_slice _ _
  fy := fun j hj ↦ ball_estimate T.price (T.split k).2.1 T.bounded T.bn T.slow
    T.time T.fastF ((T.factor hj).trans (T.lengths k).1) (A.width_follows _ _) T.forward
  fv := fun j hj ↦ ball_estimate T.price (T.split k).2.2 T.bounded T.bn T.slow
    T.time T.fastR ((T.factor hj).trans (T.lengths k).2) (A.column_follows _ _) T.reverse
  branch := by
    intro x hx
    have hh : (l.take (k.val+1) ++ l.drop (k.val+1)).Nodup := by
      rw [List.take_append_drop]
      exact T.distinct
    refine ⟨?_⟩
    simpa only [List.take_append_drop] using A.at_cut hh T.nn T.bn x hx

theorem covers : covered T.layer := by
  intro x y hc
  obtain ⟨k,hk,he⟩ := shared_stop T.gap T.stop T.long T.nn T.shift hc
  exact ⟨k,hk,(cut_eq _ _ _).mpr he⟩

end Plan

end Charts

end Radial

end PMix.Fixed
