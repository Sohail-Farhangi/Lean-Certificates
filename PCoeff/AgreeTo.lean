module

public import PCoeff.SiteGap

/-! # Close pairs agree until the first stopping prefix -/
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

variable {A} {W B : ℝ} (Z : Gap A D W B) {x y : Choices D} {j N : ℕ}


include Z in
theorem agree_to (hj : j ≤ l.length)
    (h : ∀ i < j, G.roof _ (run D x (l.take i)) ≤ (n:ℝ)/2-W)
    (hc : dist (A.width l x) (A.width l y) ≤ bsize n) :
    run D x (l.take j) = run D y (l.take j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < l.length := hj
    have he := ih hj'.le fun i hi ↦ h i (by omega)
    have hu : l.take j ++ l[j] :: l.drop (j+1) = l := by
      rw [← List.drop_eq_getElem_cons hj',List.take_append_drop]
    have hh := next_eq Z (m := l.drop (j+1)) (i:=l[j]) he (h j (by omega))
      (by rwa [hu])
    rw [List.take_succ_eq_append_getElem hj',run_eq]
    intro i hi
    rcases List.mem_append.mp hi with h₁|h₁
    · exact (run_eq D x y _).mp he i h₁
    rwa [List.mem_singleton.mp h₁]

include Z in
theorem reach_bound (x : Choices D) (hj : j < l.length) :
    G.roof _ (run D x (l.take (j+1))) ≤ G.roof _ (run D x (l.take j)) + B := by
  rw [List.take_succ_eq_append_getElem hj]
  refine (run_roof G x _ _).trans (add_le_add le_rfl ?_)
  rw [run_one (fun w ↦ G.roof _ w)]
  exact Z.length _ _

end Charts

end Radial

end PMix.Fixed
