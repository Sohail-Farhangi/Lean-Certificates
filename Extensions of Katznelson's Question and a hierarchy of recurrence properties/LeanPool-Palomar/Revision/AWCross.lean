module
public import Revision.AWAdjLimits

/-! Two auxiliary means, one for each interval. Reverse the intervals on the second term to keep a one-sided estimate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
variable {Z : Process} {M : Mean Key}
namespace Move
variable (L : Move Z)

theorem tiny (hok : liftOK M L) (y : ℕ → Field Z) (B C R : Run)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in along, ∀ᶠ j in along,
      gram M (L.starAvg (R.atI j) (y j)) (L.starGap (B.atI i) (C.atI i) (y i)) < ε := by
  filter_upwards [(hok y R).along B C (pow_pos he 2)] with i hi
  have ht := (L.converge_gap M R y (B.atI i) (C.atI i) (y i)).eventually
    (gt_mem_nhds (bound_pair he hi (embed (y i))))
  filter_upwards [ht] with j hj
  rw [gram_symm,L.dual_gap]
  exact hj

theorem small (hok : liftOK M L) (y : ℕ → Field Z) (B C : Run)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in along, ∀ᶠ j in along, gram M (L.starGap (B.atI j) (C.atI j) (y j))
      (L.starGap (B.atI i) (C.atI i) (y i)) ≤ ε := by
  filter_upwards [L.tiny hok y B C B he,L.tiny hok y C B C he] with i hi hi'
  filter_upwards [hi,hi'] with j hj hj'
  have hs (u : Field Z) : gram M u (L.starGap (C.atI i) (B.atI i) (y i)) =
      -gram M u (L.starGap (B.atI i) (C.atI i) (y i)) := by
    rw [gram_symm,gram_symm M u,starGap,starGap,gram_split,gram_split]
    ring
  rw [hs] at hj'
  rw [starGap,gram_split]
  linarith

theorem cauchy (hok : liftOK M L) (f : Field Z) :
    CauchyTest M (fun t => L.forward t f) := by
  by_contra hn
  unfold CauchyTest at hn
  push Not at hn
  obtain ⟨ε,he,h⟩ := hn
  choose b c m n hm hn hh using h
  let B : Run := ⟨m,b,hm⟩
  let C : Run := ⟨n,c,hn⟩
  let y (j : ℕ) := L.gap (B.atI j) (C.atI j) f
  let z (j : ℕ) := L.starGap (B.atI j) (C.atI j) (y j)
  have hz (j : ℕ) : ε ≤ gram M (z j) f := by
    dsimp only [z]; rw [L.dual_gap]
    exact le_of_not_gt (hh j)
  exact energy z f he hz (fun _ hε => L.small hok y B C hε)

end Move
end Walsh

end Katznelson.Lifting.Averaging
end
