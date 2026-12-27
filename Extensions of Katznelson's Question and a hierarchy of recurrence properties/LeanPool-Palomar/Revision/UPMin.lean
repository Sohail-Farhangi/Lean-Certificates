module
public import Revision.UPZero

/-! Minimal subshifts for the full row lattice and finite covers by shifted open sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace PET
variable {A : Register}

variable {K : Type}

@[simp] theorem shift_nil (x : Array A K) : shift A 0 x = x := funext fun r => congrArg x (add_zero r)

theorem shifts (a b : A.Row) (x : Array A K) :
    shift A a (shift A b x) = shift A (a+b) x := by
  ext1 r
  simp only [shift,add_assoc]

theorem unshift (a : A.Row) (x : Array A K) :
    shift A a (shift A (-a) x) = x := by
  rw [shifts]
  simp

variable [TopologicalSpace K]

structure Minimal (Y : Set (Array A K)) : Prop where
  closed : IsClosed Y
  steady : Steady A Y
  covers : ∀ U : Set (Array A K), IsOpen U → (Y ∩ U).Nonempty →
    ∃ F : Finset A.Row, ∀ x ∈ Y, ∃ a ∈ F, shift A a x ∈ U

variable [CompactSpace K]

theorem choose_minimal {E : Set (Array A K)}
    (ha : E.Nonempty) (hc : IsClosed E) (hi : Steady A E) :
    ∃ Y ⊆ E, Y.Nonempty ∧ Minimal Y := by
  let S := {B : Set (Array A K) | B.Nonempty ∧ IsClosed B ∧ Steady A B}
  have hlim : ∀ c ⊆ S, IsChain (fun a b => a ⊆ b) c → c.Nonempty →
      ∃ b ∈ S, ∀ s ∈ c, b ⊆ s := by
    intro c hs hd hn
    have : Nonempty c := hn.to_subtype
    refine ⟨⋂₀ c,⟨?_,isClosed_sInter (fun _ hb => (hs hb).2.1),?_⟩,
      fun _ hb => sInter_subset_of_mem hb⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (show IsChain (fun a b => a ⊇ b) c from hd.symm).directedOn (fun _ hb => (hs hb).1)
        (fun _ hb => (hs hb).2.1.isCompact) (fun _ hb => (hs hb).2.1)
    intro i x hx
    exact mem_sInter.mpr fun b hb => (hs hb).2.2 i _ (mem_sInter.mp hx b hb)
  obtain ⟨B,hsub,⟨hn,hc',hi'⟩,hm⟩ := zorn_superset_nonempty S hlim E ⟨ha,hc,hi⟩
  refine ⟨B,hsub,hn,hc',hi',?_⟩
  intro U ho hu
  have cover : B ⊆ ⋃ i, shift A i ⁻¹' U := by
    intro x hx
    by_contra h
    let R := B ∩ ⋂ i, shift A i ⁻¹' Uᶜ
    have hcR : IsClosed R := hc'.inter (isClosed_iInter fun i =>
      ho.isClosed_compl.preimage (shift_cont A i))
    have hiR : Steady A R := by
      intro i z hz
      refine ⟨hi' i z hz.1,mem_iInter.mpr fun j => ?_⟩
      change shift A j (shift A i z) ∉ U
      rw [shifts]
      exact mem_iInter.mp hz.2 (j+i)
    have hnR : R.Nonempty :=
      ⟨x,hx,mem_iInter.mpr (fun i he => h (mem_iUnion.mpr ⟨i,he⟩))⟩
    obtain ⟨y,hy,hy'⟩ := hu
    have he : shift A 0 y ∉ U := mem_iInter.mp
      (hm (show R ∈ S from ⟨hnR,hcR,hiR⟩) inter_subset_left hy).2 0
    exact he (by simpa using hy')
  obtain ⟨F,hF⟩ := hc'.isCompact.elim_finite_subcover _
    (fun i => ho.preimage (shift_cont A i)) cover
  refine ⟨F,fun x hx => ?_⟩
  obtain ⟨i,hi,ht⟩ := mem_iUnion₂.mp (hF hx)
  exact ⟨i,hi,ht⟩

end PET

end RegisterAction

end Katznelson.Lifting
end
