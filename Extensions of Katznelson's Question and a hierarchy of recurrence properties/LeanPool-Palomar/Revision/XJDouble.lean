module
public import Revision.XEStability

/-! A triangular separation contradicts the two iterated compact limits of a separately continuous real-valued function. -/
@[expose] public section
noncomputable section
namespace Katznelson.JointContinuity
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X]
variable {F : H → X → ℝ}

theorem double_limit [CompactSpace H] [CompactSpace X]
    (hF : ∀ s, Continuous (F s)) (hF' : ∀ x, Continuous fun s => F s x)
    (u : ℕ → H) (v : ℕ → X) {a b : ℝ}
    (lo : ∀ i j, i < j → F (u i) (v j) ≤ a)
    (hi : ∀ i j, j ≤ i → b ≤ F (u i) (v j)) : b ≤ a := by
  let q := Ultrafilter.of (atTop : Filter ℕ)
  have hq : (q : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨s,_,hs⟩ := isCompact_univ.ultrafilter_le_nhds (q.map u) (by simp)
  obtain ⟨x,_,hx⟩ := isCompact_univ.ultrafilter_le_nhds (q.map v) (by simp)
  have hs' : Tendsto u q (𝓝 s) := hs
  have hx' : Tendsto v q (𝓝 x) := hx
  apply le_trans (b:=F s x)
  · apply ge_of_tendsto ((hF s).continuousAt.tendsto.comp hx')
    apply Eventually.of_forall
    intro j
    apply ge_of_tendsto ((hF' (v j)).continuousAt.tendsto.comp hs')
    exact ((eventually_ge_atTop j).mono fun i hi' => hi i j hi').filter_mono hq
  apply le_of_tendsto ((hF' x).continuousAt.tendsto.comp hs')
  apply Eventually.of_forall
  intro i
  apply le_of_tendsto ((hF (u i)).continuousAt.tendsto.comp hx')
  exact ((eventually_gt_atTop i).mono fun j hj => lo i j hj).filter_mono hq


end Katznelson.JointContinuity
end
