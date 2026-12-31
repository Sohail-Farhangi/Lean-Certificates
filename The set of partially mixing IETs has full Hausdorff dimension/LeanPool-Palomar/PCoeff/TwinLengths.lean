module

public import PCoeff.DockKac
public import PCoeff.TwinMove

/-! # Exact volume of a box with two free widths -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}


def window (i j : Fin k) (u : ℝ) (a : Fin k) :=
  if a ∈ ({i,j} : Finset (Fin k)) then Ioc (1:ℝ) 2 else Ioc 0 u

def box (i j : Fin k) (u : ℝ) := Set.pi univ (window i j u)

theorem window_meas (i j : Fin k) (u : ℝ) (a : Fin k) :
    MeasurableSet (window i j u a) := by
  unfold window
  split <;> exact measurableSet_Ioc

theorem box_meas (i j : Fin k) (u : ℝ) :
    MeasurableSet (box i j u) := MeasurableSet.univ_pi (window_meas i j u)

theorem box_volume (h : i ≠ j) (hu : 0 < u) :
    volume (box i j u) = ENNReal.ofReal (u^(k-2)) := by
  have he (a) : volume (window i j u a) =
      if a ∉ ({i,j} : Finset (Fin k)) then ENNReal.ofReal u else 1 := by
    by_cases ha : a ∈ ({i,j} : Finset (Fin k)) <;> simp [window,ha,Real.volume_Ioc]
    norm_num
  rw [box,volume_pi,Measure.pi_pi]
  simp_rw [he]
  rw [← Finset.prod_filter,Finset.prod_const,← ENNReal.ofReal_pow hu.le]
  have hn : Finset.univ.filter (fun a ↦ a ∉ ({i,j} : Finset (Fin k))) =
      ({i,j} : Finset (Fin k))ᶜ := by ext; simp
  rw [hn,Finset.card_compl,Fintype.card_fin,Finset.card_pair h]

end Dock
end PMix.Fixed
