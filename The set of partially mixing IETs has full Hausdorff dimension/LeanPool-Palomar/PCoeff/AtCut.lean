module

public import PCoeff.Splice
public import PCoeff.StopWindow
public import PCoeff.AllStops

/-! # Verifying the projective branch at a scheduled cut -/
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


open Correlation
variable [DecidableEq ι] [Fintype ι] {W B : ℝ}

def height (x : Choices D) (l : List ι) := G.roof _ (run D x l)
def hit (G : Gauge α) (D : ι → Site α) (l : List ι) (n : ℕ) (W B : ℝ) :=
  {x : Choices D | height (G:=G) x l ∈ stopping n W B}

def at_cut (hl : (l++m).Nodup) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (x : Choices D) (hx : x ∈ hit G D l n W B) :
    Branch (A.width (D:=D) m) (A.column (m++l) x)
      (fun i j ↦ test (A.width (l++m)) (bsize n)
        ((cut D l).put x i) ((cut D l).put x j)) (enlarge A.C W B) (fsize n) (bsize n) where
  mat := A.mat (run D x l)
  pts := fun i ↦ -A.width (l++m) ((cut D l).put x i)
  scale := fun i ↦ A.scale (run D x l) (A.width m i)
  volume := A.vol _
  bound := fun z ↦ (A.norm _ z).trans (mul_le_mul_of_nonneg_right
    (stop_above hx (zero_lt_one.trans_le A.ge) hW) (norm_nonneg _))
  thin := by
    rw [column_add]
    exact (A.thin _ _ (A.column_mem _ _)).trans (stop_thin hx (zero_lt_one.trans_le A.ge) hB)
  map := by
    intro i
    rw [A.map _ _ (A.width_mem _ _),A.splice hl,smul_neg,neg_neg]
  size := by
    intro i
    have hC := zero_lt_one.trans_le A.ge
    have hs := A.size (run D x l) _ (A.width_mem m i)
    exact ⟨(stop_below hx hC hB).trans hs.1,hs.2.trans (stop_above hx hC hW)⟩
  near := by
    intro i j he
    rw [← dist_eq_norm,dist_neg_neg]
    by_contra hc
    exact he (ite_eq_right hc)

end Charts

end Radial

end PMix.Fixed
