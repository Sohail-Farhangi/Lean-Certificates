module
public import Revision.XKSlice

/-! A filtered cube of sufficiently high dimension cannot be nontrivial only at the top vertex. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G I : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
    (S : Tower G) (r : ℕ)

theorem too_large (F : Finset I) (h : 2^S.d*r < F.card) : cube S r F = ⊥ := by
  apply le_bot_iff.mp
  apply deck_le
  intro i hi
  obtain ⟨he,hf,hc⟩ := (index_mem S r F i).mp hi
  exact (h.not_ge ((Finset.card_le_card hf).trans (hc.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he.le))))).elim

theorem spike (h : 2^S.d*r < Fintype.card I) {f} (hf : f ∈ cube S r (∅ : Finset I))
    (hz : ∀ A, A ≠ Finset.univ → f A = 1) : f = 1 := by
  have hs (F : Finset I) : f ∈ cube S r F := by
    induction F using Finset.induction_on with
    | empty => exact hf
    | @insert i F _ ih =>
      have hc : cut i f = 1 := by
        funext A
        exact hz _ (fun he : A.erase i = Finset.univ =>
          Finset.notMem_erase _ _ (he.symm ▸ Finset.mem_univ i))
      simpa [hc] using delta_belongs S r i ih
  have hu := hs Finset.univ
  rwa [too_large S r _ (by simpa using h),Subgroup.mem_bot] at hu


end Katznelson.RightGroup
end
