module
public import Revision.GSmall

/-! Centered expressions have centered local increments at every sufficiently small first time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


variable {f : Phase}

theorem increment (hf : Centered f) :
    ∀ᶠ t in around, ∃ g : Phase, Centered g ∧ ∀ᶠ s in around, f (t+s) = f t + g s := by
  induction hf with
  | zero => exact Eventually.of_forall fun _ => ⟨_,.zero,Eventually.of_forall fun _ => (zero_add _).symm⟩
  | var => exact Eventually.of_forall fun _ => ⟨_,.var,Eventually.of_forall fun _ => Int.cast_add _ _⟩
  | add _ _ ih jh =>
    filter_upwards [ih,jh] with t ⟨f,hf,he⟩ ⟨g,hg,hh⟩
    refine ⟨_,hf.add hg,?_⟩
    filter_upwards [he,hh] with s h k
    rw [h,k]
    ring
  | @mul p q _ _ ih jh =>
    filter_upwards [ih,jh] with t ⟨f,hf,he⟩ ⟨g,hg,hh⟩
    refine ⟨_,((hg.scale (p t)).add (hf.scale (q t))).add (hf.mul hg),?_⟩
    filter_upwards [he,hh] with s h k
    rw [h,k]
    ring
  | scale a _ ih =>
    filter_upwards [ih] with t ⟨f,hf,he⟩
    refine ⟨_,hf.scale a,?_⟩
    filter_upwards [he] with s h
    rw [h,mul_add]
  | @round p hp ih =>
    filter_upwards [ih, (around_iff _).mpr (Witness.Near.test hp (by norm_num : (0:ℝ) < 1/4))]
      with t ⟨f,hf,he⟩ ht
    refine ⟨_,hf.round,?_⟩
    filter_upwards [he,(around_iff _).mpr (Witness.Near.test hf (by norm_num : (0:ℝ) < 1/4))]
      with s h hs
    rw [h,← Int.cast_add]
    congr 1
    apply exact_rnd
    rw [Int.cast_add,abs_lt]
    rw [abs_lt] at ht hs
    constructor <;> linarith

end Katznelson.Expressions
end
