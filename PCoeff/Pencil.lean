module

public import PCoeff.PairBound

/-! # A data-independent finite menu of possible pencils at each center -/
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

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Band
variable {i j : Fin k} {t : ℝ}

open Pressure.Gauge
variable {H : Matrix (Fin k) (Fin k) ℝ}


structure Pencil (k : ℕ) where
  mat : Matrix (Fin k) (Fin k) ℝ
  row : Fin k
  col : Fin k
  valid : mat row col ≠ 0

def shadows (B : Pencil k) (t : ℝ) (u : Block r A J m) (v : Block r A J n) :=
  paired B.mat B.row B.col t u v

def Listable (E : Set (Block r A J (m+1+n))) (c : Block r A J 1) (t L : ℝ) :=
  ∃ S : Finset (Pencil k), (S.card:ℝ) ≤ L ∧
    ∀ u : Block r A J m, ∀ v : Block r A J n, u ∈ fibre E c v → ∃ B ∈ S, shadows B t u v

include C M hs hc in
theorem charge_all {L : ℝ} (ht : 0 < t)
    (E : Set (Block r A J (m+1+n))) (c : Block r A J 1)
    (he : Listable (m:=m) (n:=n) E c t L) :
    (gauge C M).cost (m:=m) (l:=n) E c k ≤ L * (C.charge*t) := by
  obtain ⟨S,hS,h⟩ := he
  let F : Pencil k → Set (Block r A J (m+1+n)) :=
    fun B ↦ fit (m:=m) (l:=n) 1 (shadows B t)
  have hf := fun B (u : Block r A J m) (v : Block r A J n) ↦
    (show u ∈ fibre (F B) c v ↔ shadows B t u v from fibre_fit c u v _)
  have hb (B : Pencil k) : (gauge C M).cost (m:=m) (l:=n) (F B) c k ≤ C.charge*t :=
    charge_pair C M hs hc B.valid ht _ _ fun u v ↦ (hf B u v).mp
  have hp := Set.right_mem_Icc.mpr (gauge C M).ab.le
  refine ((gauge C M).cost_cover hp E c S F ?_).trans ?_
  · intro u v hu
    obtain ⟨B,hB,hh⟩ := h u v hu
    exact ⟨B,hB,(hf B u v).mpr hh⟩
  refine (Finset.sum_le_sum fun B _ ↦ hb B).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hS (mul_pos (charge_pos C hs) ht).le

end Return

end PMix.Fixed
