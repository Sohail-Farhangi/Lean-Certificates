module
public import Revision.XVDifferences

/-! The cube constraint forces finite difference degree on each layer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter
variable {G K B : Type} [Group G] [TopologicalSpace G] [Group K] [AddCommGroup B]

theorem finite_degree (S : Tower G) (π : G →* K) (j : B → K) (ji : Injective j)
    (j0 : j 0 = 1) (hj : ∀ a b, j (a-b) = j a * (j b)⁻¹) (p : R → B)
    (hw : ∀ {I : Type} [Fintype I] [DecidableEq I] (v : I → R) (x : R),
      ∃ w ∈ cube S 1 (∅ : Finset I), ∀ A : Finset I, π (w A) = j (p (x+∑ i ∈ A, v i))) :
    Additive.Fits (2^S.d) p := by
  rw [Additive.fits_iff]
  intro t ht
  funext x
  obtain ⟨w,hw,e⟩ := hw t.get x
  obtain ⟨f,hf,he⟩ := differences S π j hj p t.get x hw e _
    (List.nodup_finRange t.length)
  rw [too_large S 1 _ (by rw [List.toFinset_card_of_nodup (List.nodup_finRange _),
    List.length_finRange,ht,mul_one]; exact Nat.lt_succ_self _),Subgroup.mem_bot] at hf
  have h := he ∅ disjoint_bot_right
  have hm : (List.finRange t.length).map t.get = t := by
    apply List.ext_getElem <;> simp
  apply ji
  rw [Pi.zero_apply,j0]
  simpa only [hf, Pi.one_apply,map_one,hm,Finset.sum_empty,add_zero] using h.symm


end Katznelson.Layers
end
