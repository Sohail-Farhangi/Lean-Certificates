module
public import Covers.SampleStep

/-! Product quadrature: one marginal replacement at a time, then reverse the order of averaging. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

theorem replace_set {F : Refresh} {m : ℕ} {M δ ε : ℝ}
    (hd : 0 < δ) (hm : 0 < m) (he : Even F m M δ ε)
    (A : Finset Slot) :
    ∃ s : Grid, ∀ f : Locks → ℝ, Traced M δ ε f → ∀ (d : Dial) (k l : Locks),
      (∀ b ∉ A, k b = l b) → |s.view F f d k - s.view F f d l| ≤ A.card*ε := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨idle,fun f _ d k l h => ?_⟩
    have e : k = l := funext fun i => h _ (notMem_empty i)
    simp [e]
  | @insert a A ha ih =>
    obtain ⟨s,hs⟩ := ih
    let r := extra a m hm
    refine ⟨s.pair r,fun f hf d k l h => ?_⟩
    let v := tweak k a (l a)
    have hv (b : Slot) (hb : b ≠ a) : k b = v b := (ite_eq_right hb).symm
    have hw (b : Slot) (hb : b ∉ A) : v b = l b := by
      by_cases h' : b = a
      · subst b; exact ite_eq_left rfl
      exact (hv _ h').symm.trans (h _ (by simp [hb,h']))
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    apply (abs_sub_le _ ((s.pair r).view F f d v) _).trans
    apply add_le_add
    · rw [Grid.pair_view,Grid.pair_view]
      exact avg_bounds fun _ => extra_bound hd hm he _ hf _ hv
    · rw [Grid.pair_flip,Grid.pair_flip]
      exact avg_bounds fun _ => hs _ hf _ _ _ hw

end Katznelson.Eleven.Refreshing
end
