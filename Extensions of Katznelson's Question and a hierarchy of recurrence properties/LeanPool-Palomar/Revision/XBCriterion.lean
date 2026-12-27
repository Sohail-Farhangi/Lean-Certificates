module
public import Revision.XBForce
public import Revision.XBFinite

/-! An algebraic certificate of simultaneous compact recurrence under congruence-preserving substitutions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions

variable {g : R} {V B : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup B]
    [TopologicalSpace B] [IsTopologicalAddGroup B] [CompactSpace B]

def param (g b : R) : R := Polynomial.X + g*b

theorem param_allowed (g b : R) : Allowed g (param g b) := by simp [param,Allowed]

theorem force_return (F : R → V) (L : V →+ B)
    (hf : FiniteDegree (F ∘ param g)) (u : Mix g) (hu : u.run F = 0) :
    0 ∈ closure (Set.range (L ∘ F ∘ param g)) := by
  obtain ⟨d,hp⟩ := hf
  refine polynomial_return (dividedQ R) (hp.map L) ?_
  intro D _ W h
  let A := W.comp L
  have he (f : R) (hf : Allowed g f) (r : ℚ) :
      A (r • F f) = A (r • F Polynomial.X) := by
    obtain ⟨b,hb⟩ := hf
    have hb' : param g b = f := by rw [param,← hb,add_sub_cancel]
    have hh := projection_rat (dividedQ R) hp A h b r
    rw [Function.comp_apply,Function.comp_apply,hb',show param g 0 = Polynomial.X by simp [param]] at hh
    exact hh
  have ht := mix_projection F A he u 1
  rw [hu,one_smul,one_smul,map_zero] at ht
  change A (F (param g 0)) = _
  simpa only [param,mul_zero,add_zero] using ht.symm


end Katznelson.Additive
end
