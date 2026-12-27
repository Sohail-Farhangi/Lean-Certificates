module
public import Revision.XKHaus

/-! A finite filtration by closed normal subgroups with central successive quotients. No Lie hypothesis. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {G : Type} [Group G] [TopologicalSpace G]

structure Tower (G : Type) [Group G] [TopologicalSpace G] where
  N : ℕ → Subgroup G
  begin' : N 0 = ⊤
  step : ∀ i, N (i+1) ≤ N i
  closed : ∀ i, IsClosed (N i : Set G)
  descend : ∀ i, ∀ a ∈ N i, ∀ b, bracket a b ∈ N (i+1)
  d : ℕ
  end' : N d = ⊥

omit [TopologicalSpace G] in
theorem conjugates {H : Subgroup G} (h : ∀ a ∈ H, ∀ b, bracket a b ∈ H) :
    H.Normal where
  conj_mem a ha b := by
    have hh := H.mul_mem (H.inv_mem (h a ha b)) ha
    convert hh using 1
    rw [bracket]
    group

namespace Tower
variable (S : Tower G)

theorem anti : Antitone S.N := antitone_nat_of_succ_le S.step

instance normal (i : ℕ) : (S.N i).Normal :=
  conjugates (fun a ha b => S.step i (S.descend i a ha b))

theorem ended {i : ℕ} (hi : S.d ≤ i) : S.N i = ⊥ := by
  apply le_bot_iff.mp
  exact (S.anti hi).trans S.end'.le

theorem commute {L : Type} [Group L] (f : G →* L) (i : ℕ) (hf : S.N (i+1) ≤ f.ker)
    {a : G} (ha : a ∈ S.N i) (b : G) : Commute (f a) (f b) := by
  have h := hf (S.descend i a ha b)
  rw [MonoidHom.mem_ker,bracket,map_mul,map_mul,map_mul,map_inv,map_inv,
    mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

end Tower


end Katznelson.RightGroup
end
