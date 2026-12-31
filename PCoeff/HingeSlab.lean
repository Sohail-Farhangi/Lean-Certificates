module

public import PCoeff.HingeFan
public import PCoeff.TwinLengths

/-! # Disjoint windows on the width coordinates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

open Radial
variable {u δ : ℝ}


def panes (i j w : Fin k) (a u : ℝ) (m : Fin k) :=
  if m = w then Ioc (1:ℝ) 2 else if m = j then Ioc 0 u
    else if m = i then Ioc a (2*a) else Ioc (2*a) (3*a)

def slab (i j w : Fin k) (a u : ℝ) := Set.pi univ (panes i j w a u)

theorem slab_meas (i j w : Fin k) (a u : ℝ) : MeasurableSet (slab i j w a u) := by
  apply MeasurableSet.univ_pi
  intro m
  unfold panes
  split_ifs <;> exact measurableSet_Ioc

theorem slab_volume (h : w ≠ j) (ha : 0 < a) (hu : 0 < u) (i : Fin k) :
    volume (slab i j w a u) = ENNReal.ofReal (u * a^(k-2)) := by
  have he (m : Fin k) : volume (panes i j w a u m) =
      (if m = j then ENNReal.ofReal u else 1) *
      (if m ∉ ({w,j} : Finset (Fin k)) then ENNReal.ofReal a else 1) := by
    unfold panes
    split_ifs <;> simp_all [Real.volume_Ioc,show 2*a-a = a by ring,show 3*a-2*a = a by ring]
    norm_num
  rw [slab,volume_pi,Measure.pi_pi,ENNReal.ofReal_mul hu.le]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',← Finset.prod_filter,Finset.prod_const,
    ← ENNReal.ofReal_pow ha.le]
  have hn : Finset.univ.filter (fun m ↦ m ∉ ({w,j} : Finset (Fin k))) =
      ({w,j} : Finset (Fin k))ᶜ := by ext; simp
  rw [hn,Finset.card_compl,Fintype.card_fin,Finset.card_pair h,ite_eq_left (Finset.mem_univ _)]

end Hinge

end Prism
end PMix.Fixed
