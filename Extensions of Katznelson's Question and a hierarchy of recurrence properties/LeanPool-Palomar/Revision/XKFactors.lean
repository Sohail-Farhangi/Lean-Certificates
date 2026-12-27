module
public import Revision.XKTower

/-! Induction from the final layer shows that every successive quotient is compact Hausdorff. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
variable [Right G]

theorem Tower.quotient (S : Tower G) (i : ℕ) : T2Space (G ⧸ S.N i) := by
  suffices ∀ k : ℕ, ∀ j : ℕ, S.d ≤ j+k → T2Space (G ⧸ S.N j) from
    this S.d i (by omega)
  intro k
  induction k with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj
    apply haus _ (S.closed j) (MonoidHom.id G) continuous_id surjective_id
    · simp
    intro a ha b
    rw [S.ended hj,Subgroup.mem_bot] at ha
    rw [ha,map_one]
    exact Commute.one_left _
  | succ k ih =>
    intro j hj
    have := ih (j+1) (by omega)
    apply haus _ (S.closed j) (QuotientGroup.mk' (S.N (j+1))) QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective
    · rw [QuotientGroup.ker_mk']
      exact S.step j
    intro a ha
    exact S.commute _ j (by rw [QuotientGroup.ker_mk']) ha


end Katznelson.RightGroup
end
