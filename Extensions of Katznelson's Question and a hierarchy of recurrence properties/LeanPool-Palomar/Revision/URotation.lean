module
public import Revision.USkew

/-! Controlling powers in arbitrary compact groups via the second difference theorem. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open Paper
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
omit [CompactSpace K] in
theorem shrink {U : Set K} (hu : U ∈ 𝓝 1) :
    ∃ V ∈ 𝓝 (1:K), ∀ a ∈ V, ∀ b ∈ V, b*a⁻¹ ∈ U := by
  obtain ⟨A,ha,B,hb,he⟩ := mem_nhds_prod_iff.mp
    ((continuous_snd.mul continuous_fst.inv).continuousAt (x:=((1:K),1))
      (show U ∈ 𝓝 ((1:K)*1⁻¹) by simpa using hu))
  exact ⟨A ∩ B,inter_mem ha hb,fun _ h _ k => he (a:=(_, _)) ⟨h.1,k.2⟩⟩

theorem placed_powers (g : K) {U : Set K} (hu : U ∈ 𝓝 1) :
    ∃ B : Box, ∀ t ∈ B.region, g^t ∈ U := by
  classical
  obtain ⟨V,hv,h⟩ := shrink hu
  obtain ⟨W,hw,hw'⟩ := shrink hv
  obtain ⟨q,_,c,hc⟩ := palette hw
  let R : Set ℤ := {a | g^a ∈ W}
  let I := Set.range (fun n : ℤ => c (g^n))
  choose f hf using fun i : I => i.property
  have hs : Syndetic R := by
    refine ⟨Finset.univ.image (fun i : I => -f i),fun t => ?_⟩
    let i : I := ⟨_,Set.mem_range_self t⟩
    refine ⟨-f i,Finset.mem_image_of_mem _ (Finset.mem_univ i),?_⟩
    change g^(t + -f i) ∈ W
    rw [zpow_add,zpow_neg]
    exact hc _ _ (hf i)
  have he (a b : ℤ) : g^(a+b)*(g^a)⁻¹ = g^b := by
    rw [add_comm,zpow_add,mul_inv_cancel_right]
  have hd (t : ℤ) (ht : t ∈ Diff R) : g^t ∈ V := by
    obtain ⟨a,ha,hb⟩ := ht
    rw [← he a t]
    exact hw' _ ha _ hb
  obtain ⟨B,hB⟩ := second_difference (positive_syndetic hs)
  refine ⟨B,fun t ht => ?_⟩
  obtain ⟨a,ha,hb⟩ := hB ht
  rw [← he a t]
  exact h _ (hd _ ha) _ (hd _ hb)

end Katznelson.Lifting
end
