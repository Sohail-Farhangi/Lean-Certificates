module
public import Revision.ZABTails

/-! A product separated from the pivot has a centered two-copy representation at every sufficiently late time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
open Branch
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
namespace Drift
variable (F : Drift φ) {Y : Base φ} {p q r : Poly} {i j : ℕ}
variable {F} {d : ℕ} {Q W : Set Poly} {x y z : R}
theorem Bunch.couple (h : F.Bunch Y i Q z) (s : F.Stage Y i d) (hw : Within d Q)
    (hq : q.natDegree ≤ d+1) (hf : Fresh i q Q) :
    ∀ᶠ n : ℤ in atTop, ∃ W, Q ⊆ W ∧ Comes q n Q W ∧ F.Bunch Y i W (F.move q n z * z) := by
  induction h with
  | @base u hu =>
    refine Eventually.of_forall fun n => ⟨∅,Set.Subset.rfl,fun _ h => h.elim,Bunch.base ?_⟩
    exact Y.S.mul_mem ((s.member hq _ (F.move_mem i q n)).mem hu) hu
  | @add p Q x z hx hfr h ih =>
    have hp := hw p (Set.mem_insert _ _)
    have h' := ih (fun _ h => hw _ (Set.mem_insert_of_mem _ h))
      (fun _ h => hf _ (Set.mem_insert_of_mem _ h))
    have he := fresh_pair q hfr h.finite
    have hne : i+1 < (p-q).natDegree :=
      lt_of_not_ge (fun h => hf p (Set.mem_insert _ _) (Branch.Near.symm h))
    rcases eq_or_lt_of_le (show i+2 ≤ (p-q).natDegree by omega) with heq|hlt
    · filter_upwards [h',he,s.pair hp hq heq.symm hx] with n hn hn' hl
      obtain ⟨W,hs,hw,hb⟩ := hn
      refine ⟨insert p W,Set.insert_subset_insert hs,hw.left p,?_⟩
      rw [map_mul,mul_mul_mul_comm]
      exact Bunch.add hl (hn' W hw).1 hb
    filter_upwards [h',he,long_away hlt p] with n hn hn' hl
    obtain ⟨W,hs,hw,hb⟩ := hn
    refine ⟨insert (spin q n p) (insert p W),
      (Set.insert_subset_insert hs).trans (Set.subset_insert _ _),hw.both p,?_⟩
    rw [map_mul,mul_mul_mul_comm, mul_assoc]
    refine Bunch.add (s.spin_lit hq hx n) ?_ (Bunch.add hx (hn' W hw).1 hb)
    intro r hr
    rcases Set.mem_insert_iff.mp hr with hr'|hr'
    · rwa [hr']
    exact (hn' W hw).2 _ hr'
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
