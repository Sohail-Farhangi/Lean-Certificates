module
public import Revision.XOSigns

/-! Remark 11.2: no four open sets avoiding antipodes can cover the three-sphere. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised.Antipodes
open Finset
open Set Filter Topology Function
open TopologicalSpace

open scoped Quaternion
open Cubical Spin

theorem remark11_2 (U : Fin 4 → Set Spin) (hu : ∀ i, IsOpen (U i))
    (hc : ∀ y, ∃ i, y ∈ U i) :
    ∃ i, ∃ y ∈ U i, rot (root 2) * y ∈ U i := by
  by_contra! hn
  let g (i : Fin 4) (y : Spin) := Metric.infDist y (U i)ᶜ
  have hp (i) (y : Spin) : y ∈ U i ↔ 0 < g i y := by
    have ht : (U i)ᶜ.Nonempty := by
      by_cases h : (1:Spin) ∈ U i
      · exact ⟨_,hn i 1 h⟩
      exact ⟨1,h⟩
    simpa using ((hu i).isClosed_compl.notMem_iff_infDist_pos (x:=y) ht)
  obtain ⟨y,he⟩ := common g (fun i => Metric.continuous_infDist_pt _)
  obtain ⟨i,hi⟩ := hc y
  obtain ⟨j,hj⟩ := hc (rot (root 2) * y)
  have h₁ := (hp i y).mp hi
  have h₂ := (hp j _).mp hj
  have h₃ := not_lt.mp (mt (hp i _).mpr (hn i _ hi))
  have h₄ := not_lt.mp (mt (hp j _).mpr fun h => hn j y h hj)
  linarith [he i,he j]


end Katznelson.Revised.Antipodes
end
