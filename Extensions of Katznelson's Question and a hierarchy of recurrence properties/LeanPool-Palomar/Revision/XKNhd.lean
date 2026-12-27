module
public import Revision.XKUnique

/-! A neighborhood version of high dimensional corner uniqueness. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G I : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
    (S : Tower G) (r : ℕ)

theorem diagonal [CompactSpace G] [T2Space G] [Right G]
    (h : 2^S.d*r < Fintype.card I) (g : G) (hg : g ≠ 1) :
    ∃ V : Set G, IsOpen V ∧ g ∈ V ∧ ∀ f ∈ cube S r (∅ : Finset I), f Finset.univ = 1 →
      ¬ ∀ A, A ≠ Finset.univ → f A ∈ V := by
  let t : Finset I → G := fun A => if A = Finset.univ then 1 else g
  have ht : t ∉ cube S r ∅ := by
    intro h'
    have hc : mask (∅ : Finset I) g ∈ cube S r ∅ :=
      on_piece S r (k:=0) (by simp [S.begin']) (by simp) (by simp)
    have he := spike S r h ((cube S r ∅).mul_mem h' ((cube S r ∅).inv_mem hc))
      (fun A ha => by simp [t,ha,mask_value])
    exact hg (by simpa [t,mask_value] using congrFun he Finset.univ)
  obtain ⟨u,hu,hv⟩ := isOpen_pi_iff'.mp (cube_closed S r (∅ : Finset I)).isOpen_compl t ht
  refine ⟨⋂ A : {A : Finset I // A ≠ Finset.univ}, u A.val,
    isOpen_iInter_of_finite (fun i => (hu _).1), Set.mem_iInter.mpr (fun A => ?_),?_⟩
  · simpa [t,A.property] using (hu A.val).2
  intro f hf he hh
  apply hv _ hf
  rw [Set.mem_univ_pi]
  intro A
  by_cases ha : A = Finset.univ
  · subst A; simpa [t,he] using (hu Finset.univ).2
  exact Set.mem_iInter.mp (hh _ ha) ⟨A,ha⟩


end Katznelson.RightGroup
end
