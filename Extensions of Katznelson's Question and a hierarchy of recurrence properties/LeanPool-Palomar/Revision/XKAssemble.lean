module
public import Revision.XKGrow

/-! Add the pieces in decreasing weight. Each new piece is central modulo the previously added ones. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {G I : Type} [Group G] [TopologicalSpace G] [Right G]
    {K M R : Subgroup G} [CompactSpace K]
theorem assemble (D : Finset I) (H : I → Subgroup G) (w : I → ℕ)
    (hM : M ≤ K) (hc : ∀ i ∈ D, IsClosed (H i : Set G))
    (hH : ∀ i ∈ D, H i ≤ M)
    (h : ∀ (B : Subgroup G), Clean K B → R ≤ B → B ≤ M →
      ∀ i ∈ D, (∀ j ∈ D, w i < w j → H j ≤ B) →
      ∀ a ∈ H i, ∀ y ∈ K, bracket a y ∈ B)
    (A : Finset I) (ha : A ⊆ D) (B : Subgroup G) (hB : Clean K B)
    (hr : R ≤ B) (hb : B ≤ M) (hs : ∀ j ∈ D, j ∉ A → H j ≤ B) :
    ∃ C : Subgroup G, Clean K C ∧ B ≤ C ∧ C ≤ M ∧ ∀ j ∈ D, H j ≤ C := by
  classical
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases hh : A.Nonempty
    case neg => exact ⟨B,hB,le_rfl,hb,fun j hj => hs j hj fun hj => hh ⟨j,hj⟩⟩
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image A w hh
    have hiD := ha hi
    have hn := hB.grow ((hH i hiD).trans hM) (hc i hiD)
      (h B hB hr hb i hiD (fun j hj hj' => hs j hj fun hjA => hj'.not_ge (hmax j hjA)))
    have hsub := Finset.erase_subset i A
    obtain ⟨C,hC,he,hc',hd⟩ := ih (A.erase i) (Finset.erase_ssubset hi) (hsub.trans ha)
      (H i ⊔ B) hn (hr.trans le_sup_right) (sup_le (hH i hiD) hb)
      (by
        intro j hj hj'
        by_cases hji : j = i
        · rw [hji]; exact le_sup_left
        exact (hs j hj fun hja => hj' (Finset.mem_erase.mpr ⟨hji,hja⟩)).trans le_sup_right)
    exact ⟨C,hC,le_sup_right.trans he,hc',hd⟩


end Katznelson.RightGroup
end
