module

public import PCoeff.DeckTouch

/-! # Bounding critical mass for a fixed pattern -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

namespace Pack
variable (D : Pack G C ρ n ι η)

open Radial
variable {d q : ℕ} {x : Space d} {r : ℝ} (V : Plane G d)

theorem same (s : Finset (List (ι ⊕ η))) {p : List Bool} (hr : 0 < r)
    (ht : ∀ w ∈ s, D.Touch V w x r) (hp : ∀ w ∈ s, w.map tag = p) :
    ∑ w ∈ s, G.wt G.b (D.join w) ≤ V.cost * r^(d-1) := by
  rcases s.eq_empty_or_nonempty with hs|⟨v,hv⟩
  · rw [hs,Finset.sum_empty]
    exact mul_nonneg V.cost_nn (by positivity)
  have hh (w : s) := D.align (D.parse ((hp _ w.property).trans (hp v hv).symm)).1
  choose f hf using hh
  have hi : Function.Injective f := by
    intro u w hu
    exact Subtype.ext ((D.parse ((hp _ u.property).trans (hp _ w.property).symm)).2
      ((hf u).symm.trans ((congrArg List.ofFn hu).trans (hf w))))
  let t := Finset.univ.image f
  have he : ∑ w ∈ s, G.wt G.b (D.join w) = ∑ z ∈ t, G.wt G.b z := by
    rw [← Finset.sum_coe_sort s (fun w ↦ G.wt G.b (D.join w))]
    unfold t
    rw [Finset.sum_image hi.injOn]
    exact Finset.sum_congr rfl fun w _ ↦ (Site.congr_word
      (fun z ↦ G.wt G.b z) ((hf w).trans (D.join_list _).symm)).symm
  rw [he]
  have hv' := (G.sums (Coin.top_mem G) (t : Set (Word α (D.depth v)))).sum_le_tsum t
    (fun _ _ ↦ G.term_nn _ _ _)
  apply le_trans (b := G.mass (t : Set (Word α (D.depth v))) G.b)
  · apply le_trans _ hv'
    exact (Finset.sum_congr rfl (fun w hw ↦
      (Set.indicator_of_mem (show w ∈ (t : Set (Word α (D.depth v))) from hw) (G.wt G.b)).symm)).le
  unfold Plane.cost
  rw [mul_assoc,← mul_pow]
  have := V.bound
  apply V.volume _ x _ (by positivity)
  intro u hu
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp (show u ∈ t from hu)
  rw [D.rewrite_tile V (hf w)]
  exact D.near V (ht _ w.property)

end Pack

end Deck

end PMix.Fixed
