module

public import PCoeff.Layer
public import PCoeff.LayerSum

/-! # Close-pair probability, summed over stops -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Law ι} {L : ℝ}

open Correlation
variable {d n : ℕ} {x : ι → Space d} {C H U S b A : ℝ}

namespace Layer
variable (T : Layer P x C H U S b L A n)


theorem bound (hd : 1 ≤ d) (hC : 0 < C) (hS : 0 < S)
    (hb : b ∈ Ioc (0:ℝ) 1) (hL : 0 ≤ L) (hA : 1 ≤ A) (hn : rad n ≤ b) :
    P.avg (fun i ↦ P.avg (T.pairs i)) ≤
      L * (pairCost d C H U 1 1*A*A * S^d * b^(d-1)) := by
  have h := zero_le_one.trans hA
  refine (T.cut.piece_bound T.stop (test x b) T.saved T.wt
    (fun i j ↦ (test_mem _ _ _ _).1)).trans (mul_le_mul_of_nonneg_left ?_ hL)
  refine (projective_pairs hd hC hS hb h h T.sy T.sv n hn
    T.fy T.fv T.D_mem T.D_symm T.active).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pair_cost_bound d hC T.sy.un hA hA) (pow_pos hS _).le)
    (pow_pos hb.1 _).le

end Layer

def covered {m : ℕ} (T : Fin m → Layer P x C H U S b L A n) :=
  ∀ i j, dist (x i) (x j) ≤ b →
    ∃ k, i ∈ (T k).stop ∧ (T k).cut.put i = (T k).cut.put j

theorem all_stops {m : ℕ} (T : Fin m → Layer P x C H U S b L A n) (hs : covered T)
    (hd : 1 ≤ d) (hC : 0 < C) (hS : 0 < S)
    (hb : b ∈ Ioc (0:ℝ) 1) (hL : 0 ≤ L) (hA : 1 ≤ A) (hn : rad n ≤ b) :
    count P x b ≤ m * (L * (pairCost d C H U 1 1*A*A * S^d * b^(d-1))) := by
  refine P.union (test x b) (fun k ↦ (T k).pairs) (fun k ↦ (T k).pairs_nn)
    ?_ (fun k ↦ (T k).bound hd hC hS hb hL hA hn)
  intro i j hij
  have hh : dist (x i) (x j) ≤ b := by
    by_contra hc
    exact hij (ite_eq_right hc)
  obtain ⟨k,hk⟩ := hs i j hh
  exact ⟨k,le_of_eq (ite_eq_left hk).symm⟩

end Radial

end PMix.Fixed
