module
public import Revision.XQSaturation
public import Revision.XQInjective

/-! One hit on the continuation quotient suffices for a hit of every jointly intersective family in the original system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

open Lifting.Averaging.Positive
variable {F : List Pol} {U : Set X}

theorem pullback_hit (hm : T.Minimal) (h : JointRoot F) (ho : IsOpen U)
    (x : X) (a : ℤ) (hx : ∀ p ∈ 0 :: F, T (p.eval a) x ∈ nearSet T U) :
    ∃ n : ℤ, ∃ z ∈ U, ∀ p ∈ F, T (p.eval n) z ∈ U := by
  classical
  let f := fun p => bend p a
  let D := (0 :: F).toFinset
  let H := (D.image f).erase 0
  have hi : Set.InjOn f ↑D := fun _ hp _ hq =>
    bend_unique h a (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq)
  let w := Function.invFunOn f ↑D
  have hw (p : Pol) (hp : p ∈ 0 :: F) : w (bend p a) = p :=
    hi.leftInvOn_invFunOn (List.mem_toFinset.mpr hp)
  let V := fun p : Pol => T ((w p).eval a) ⁻¹' U
  have hv (p : Pol) (hp : p ∈ 0 :: F) : V (bend p a) = T (p.eval a) ⁻¹' U := by
    simp only [V,hw _ hp]
  have h0 : V 0 = U := by
    have he := hv 0 (by simp)
    rw [show bend 0 a = 0 by simp [bend],eval_zero] at he
    rw [he]; ext z; simp [T.zero]
  have hh : Proper H := by
    refine ⟨?_,fun p hp => (Finset.mem_erase.mp hp).1⟩
    intro p hp
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hp).2
    exact bend_zero _ _

  have hbase : x ∈ nearSet T U := by simpa [T.zero] using hx 0 (by simp)
  obtain ⟨y,hy,he⟩ := hbase
  have hr : Ready T H 0 V Set.univ y := by
    refine ⟨h0.symm ▸ ho,fun p _ => ho.preimage (T.cont _),
      by rwa [h0],?_,isOpen_univ,fun _ _ _ _ => trivial,trivial,?_⟩
    · intro p hp
      obtain ⟨p,hpp,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hp).2
      have hp' := List.mem_toFinset.mp hpp
      rw [show f p = bend p a from rfl,hv p hp']
      exact whole_near _ x (near_time _ (hx _ hp')) y he
    intro p hp e
    exact ((nonconstant hh hp).not_ge e).elim
  obtain ⟨n,_,z,⟨hz,_⟩,hu,_⟩ := saturation_pet hm hh _ _ _ hr ∅ (by simp [Center]) 0
  refine ⟨a+n,z,by rwa [←h0],fun p hp => ?_⟩
  have h' : p ∈ 0 :: F := List.mem_cons_of_mem _ hp
  rw [← times_bend]
  have hb : T ((bend p a).eval n) z ∈ V (bend p a) := by
    by_cases hn : bend p a = 0
    · rwa [hn,eval_zero,T.zero]
    exact hu _ (Finset.mem_erase.mpr ⟨hn,Finset.mem_image_of_mem f (List.mem_toFinset.mpr h')⟩)
  rwa [hv _ h'] at hb


end Katznelson.Progression
end
