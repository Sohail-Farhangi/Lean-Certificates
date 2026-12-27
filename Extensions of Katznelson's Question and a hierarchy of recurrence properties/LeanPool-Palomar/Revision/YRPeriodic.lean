module
public import Revision.YRPower

/-! The subspace of vectors with some integer period; no common period is assumed for the whole space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.RationalPart
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Joining ZeroMean.Realized
variable {Z : Process} {J : Law Z}

def per (Z : Process) : Submodule ℝ (Space Z) where
  carrier := {x | ∃ d : ℤ, d ≠ 0 ∧ ∀ i : ℤ, (power Z).A (d*i) x = x}
  zero_mem' := ⟨1,one_ne_zero,fun i => map_zero _⟩
  add_mem' := by
    rintro x y ⟨d,hd,hx⟩ ⟨e,he,hy⟩
    refine ⟨d*e,mul_ne_zero hd he,fun i => ?_⟩
    rw [map_add,mul_assoc,hx,show d*(e*i) = e*(d*i) by ring,hy]
  smul_mem' := by
    rintro c x ⟨d,hd,hx⟩
    exact ⟨d,hd,fun i => by rw [map_smul,hx]⟩

theorem in_per {x : Space Z} {d : ℤ} (hd : d ≠ 0) (h : (power Z).A d x = x) : x ∈ per Z := by
  let V : Powers (Space Z) := {
    A i := (power Z).A (d*i)
    zero z := by rw [mul_zero,(power Z).zero]
    add i j z := by rw [mul_add,(power Z).add] }
  exact ⟨d,hd,V.all ((V.mem x).mpr (by simpa only [V,mul_one] using h))⟩


end Katznelson.Lifting.Averaging.RationalPart
end
