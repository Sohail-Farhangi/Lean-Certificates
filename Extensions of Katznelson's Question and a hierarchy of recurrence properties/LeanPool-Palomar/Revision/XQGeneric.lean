module
public import Revision.XQZero
public import Revision.XQBaire

/-! A generic starting point admits all finite replications of the linear pattern along a single stream. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

variable {I : Type} [Fintype I] {u : I → ℤ}

theorem generic_linear (hm : T.Minimal) (hu : Injective u) (hn : ∀ i, u i ≠ 0)
    {V : I → Set X} (hv : ∀ i, IsOpen (V i))
    {U : Set X} (ho : IsOpen U)
    {x : X} (hb : x ∈ U) (hx : ∀ i, x ∈ nearSet T (V i)) (l : ℤ) :
    ∃ z ∈ U, ∃ a : Stream' ℤ, (∀ k, Hindman.FS a k → 0 < k) ∧
      ∀ D : Finset ℤ, (∀ k ∈ D, Hindman.FS a k) →
        ∃ n : ℤ, l ≤ n ∧ ∀ k ∈ D, ∀ i, T (u i*(k*n)) z ∈ V i := by
  classical
  obtain ⟨a,ha,h⟩ := sparse hu hn
  let J := {D : Finset ℤ // ∀ k ∈ D, Hindman.FS a k}
  let F (D : J) := {z | ∃ n : ℤ, l ≤ n ∧ ∀ k ∈ D.val, ∀ i, T (u i*(k*n)) z ∈ V i}
  have hf (D : J) : IsOpen (F D) := by
    simp only [F,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
    apply isOpen_iUnion
    intro n
    refine IsOpen.inter (isOpen_const) ?_
    exact isOpen_biInter_finset fun k _ => isOpen_iInter_of_finite fun i =>
      (hv i).preimage (T.cont _)
  let K := U ∩ ⋂ i, nearSet T (V i)
  have hk : IsOpen K := ho.inter (isOpen_iInter_of_finite fun i => near_open hm (hv i))

  have hd (D : J) (O : Set X) (oo : IsOpen O) (he : (O ∩ K).Nonempty) : (O ∩ F D).Nonempty := by
    obtain ⟨y,hy,_,hy'⟩ := he
    have hne (v : I × ↥D.val) : u v.1 * v.2.val ≠ 0 :=
      mul_ne_zero (hn _) (ha _ (D.property _ v.2.property)).ne'
    obtain ⟨n,he,z,hz,hw⟩ := late_zero (h _ D.property) hne
      (V:=fun v => V v.1) (fun _ => hv _) oo hy (fun v => Set.mem_iInter.mp hy' v.1) l
    exact ⟨z,hz,n,he,fun k hk i => by rw [← mul_assoc]; exact hw (i,⟨k,hk⟩)⟩
  obtain ⟨z,hz,h'⟩ := simultaneous_open hk ⟨x,hb,Set.mem_iInter.mpr hx⟩ F hf hd
  exact ⟨z,hz.1,a,ha,fun D hD => h' ⟨D,hD⟩⟩


end Katznelson.Progression
end
