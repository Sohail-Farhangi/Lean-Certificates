module
public import Revision.UProcess

/-! A common finite family of centered increments may be chosen after the first parameter. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


theorem prepare {F : Set Time} (hF : F.Finite) (hc : ∀ p ∈ F, IntegralCentered p) :
    ∀ᶠ t in around, ∃ H : Set Time, H.Finite ∧ (∀ p ∈ H, IntegralCentered p) ∧
      ∀ᶠ s in around, ∀ p ∈ F, ∃ g ∈ H, p (t+s) = p t + g s := by
  filter_upwards [(eventually_all_finite hF).mpr (fun f hf => increment (hc f hf))] with t ht
  choose g hg he' using fun f : F => ht f f.property
  let k := fun p : F => fun s => rnd (g p s)
  have := hF.fintype
  refine ⟨Set.range k,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact (hg p).round
  filter_upwards [eventually_all.mpr he'] with s h p hp
  have hh := h ⟨p,hp⟩
  change (p (t+s) : ℝ) = (p t:ℝ) + g ⟨p,hp⟩ s at hh
  have hk : g ⟨p,hp⟩ s = ((p (t+s)-p t : ℤ):ℝ) := by rw [Int.cast_sub]; linarith
  refine ⟨_,Set.mem_range_self (⟨p,hp⟩ : F),?_⟩
  simp only [k,hk,rnd_int,add_sub_cancel]

end Katznelson.Lifting
end
