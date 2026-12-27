module
public import Revision.XKStart
public import Revision.XKAssemble
public import Revision.XKControl

/-! Refining a central layer while retaining the generated subgroup. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
variable [Right G] {I : Type}

def deck (H : I → Subgroup G) (D : Finset I) : Subgroup G := ⨆ i ∈ D, H i

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] [Right G] in
theorem inside_deck (H : I → Subgroup G) {D : Finset I} {i : I} (hi : i ∈ D) :
    H i ≤ deck H D := le_iSup₂_of_le i hi le_rfl

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] [Right G] in
theorem deck_le {H : I → Subgroup G} {D : Finset I} {B : Subgroup G}
    (h : ∀ i ∈ D, H i ≤ B) : deck H D ≤ B := iSup₂_le h

/-- The commutator test permits replacing the ambient layer by the next layer. -/
theorem peel (S : Tower G) (D : Finset I) (H : I → Subgroup G) (w : I → ℕ)
    (hc : ∀ i ∈ D, IsClosed (H i : Set G))
    (hx : ∀ i ∈ D, ∀ j ∈ D, ∀ a ∈ H i, ∀ b ∈ H j,
      bracket a b ∈ deck H (D.filter fun l => w i < w l))
    (r : ℕ) (hk : IsClosed ((deck H D ⊔ S.N r : Subgroup G) : Set G)) :
    IsClosed ((deck H D ⊔ S.N (r+1) : Subgroup G) : Set G) := by
  let K := deck H D ⊔ S.N r
  let M := deck H D ⊔ S.N (r+1)
  have hM : M ≤ K := sup_le_sup_left (S.step r) _
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk.isCompact
  have hi (i) (h : i ∈ D) : H i ≤ M := (inside_deck H h).trans le_sup_left
  suffices h : ∀ (B : Subgroup G), Clean K B → S.N (r+1) ≤ B → B ≤ M →
      ∀ i ∈ D, (∀ j ∈ D, w i < w j → H j ≤ B) →
      ∀ a ∈ H i, ∀ y ∈ K, bracket a y ∈ B by
    obtain ⟨C,hC,hr,hm,hg⟩ := assemble D H w hM hc hi h D (Finset.Subset.refl _)
      (S.N (r+1)) (S.base _ (le_sup_right.trans hM)) le_rfl le_sup_right
      (fun _ h h' => (h' h).elim)
    have he : C = M := le_antisymm hm (sup_le (deck_le hg) hr)
    exact (he ▸ hC : Clean K M).closed
  intro B hb hr _ i hiD hg a ha y hy
  obtain ⟨L,hL⟩ := hb.control (hM (hi _ hiD ha))
  apply (hL y hy).mp
  suffices hl : K ≤ L from hl hy
  apply sup_le
  · apply deck_le
    intro j hj b hbj
    apply (hL b (hM (hi _ hj hbj))).mpr
    exact (deck_le (D:=D.filter fun l => w i < w l) (fun l hl =>
      hg _ (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2)) (hx i hiD j hj a ha b hbj)
  intro b hbj
  apply (hL b (Subgroup.mem_sup_right hbj)).mpr
  have hv := B.inv_mem (hr (S.descend r b hbj a))
  simpa [bracket,mul_assoc] using hv

theorem closed_generated (S : Tower G) (D : Finset I) (H : I → Subgroup G) (w : I → ℕ)
    (hc : ∀ i ∈ D, IsClosed (H i : Set G))
    (hx : ∀ i ∈ D, ∀ j ∈ D, ∀ a ∈ H i, ∀ b ∈ H j,
      bracket a b ∈ deck H (D.filter fun l => w i < w l)) :
    IsClosed (deck H D : Set G) := by
  have hu (r : ℕ) : IsClosed ((deck H D ⊔ S.N r : Subgroup G) : Set G) := by
    induction r with
    | zero => simp [S.begin']
    | succ r ih => exact peel S D H w hc hx r ih
  simpa [S.end'] using hu S.d


end Katznelson.RightGroup
end
