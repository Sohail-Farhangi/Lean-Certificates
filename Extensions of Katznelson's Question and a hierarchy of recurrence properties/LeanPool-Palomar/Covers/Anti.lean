module
public import Covers.Recover

/-! Complementary coordinates turn every nonempty closed parameter space into an antichain. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal


def complementary (p : Profile) : Profile := fun t =>
  if (Nat.unpair t).2 = 0 then p (Nat.unpair t).1 else !(p (Nat.unpair t).1)

theorem complementary_cont : Continuous complementary := by
  apply continuous_pi
  intro t
  unfold complementary
  by_cases h : (Nat.unpair t).2 = 0
  · simp only [h,ite_true]; exact continuous_apply _
  simp only [h,ite_false]
  exact (continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply _)

theorem incomparable (p q : Profile)
    (h : ∀ i, complementary p i = false → complementary q i = false) : p = q := by
  funext i
  have h₁ := h (Nat.pair i 0)
  have h₂ := h (Nat.pair i 1)
  simp only [complementary,Nat.unpair_pair] at h₁ h₂
  cases hp : p i <;> cases hq : q i <;> simp_all

theorem recode (S : Set Profile) (hn : S.Nonempty) (hs : IsClosed S) :
    ∃ W : Set Profile, W.Nonempty ∧ IsClosed W ∧ Antichain W ∧ Nonempty (S ≃ₜ W) := by
  let W := complementary '' S
  refine ⟨W,hn.image _,(hs.isCompact.image complementary_cont).isClosed,?_,?_⟩
  · rintro ⟨_,p,_,rfl⟩ ⟨_,q,_,rfl⟩ he
    exact Subtype.ext (congrArg complementary (incomparable _ _ he))
  let g : S → W := fun x => ⟨complementary x.val,x.val,x.property,rfl⟩
  have hi : Injective g := by
    intro x y e
    have he : complementary x.val = complementary y.val := congrArg Subtype.val e
    exact Subtype.ext (incomparable _ _ (by rw [he]; exact fun _ h => h))
  have ho : Surjective g := by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  have hc : Continuous g := (complementary_cont.comp continuous_subtype_val).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective g ⟨hi,ho⟩) hc⟩

end Katznelson.Eleven.Tempo
end
