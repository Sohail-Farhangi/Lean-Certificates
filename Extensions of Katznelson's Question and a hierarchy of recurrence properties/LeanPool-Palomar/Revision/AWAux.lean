module
public import Revision.AWMap

/-! Passing one adjoint average to the extended mean; shift invariance places the hidden translate in the bracket. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
variable {Z : Process} {M : Mean Key}
namespace Move
variable (L : Move Z)

def embed (f : Field Z) : Field Z := f ∘ tail

def aux (y : ℕ → Field Z) (t : ℤ) : Field Z := fun x =>
  L.forward t (L.back ((x 0).2 + t) (y (x 0).1)) (tail x)

def pairing (y : ℕ → Field Z) (t : ℤ) (g : Field Z) (x : Key) :=
  ⟪(L.forward t (L.back (x 0).2 (y (x 0).1)) (tail x)).vec,(g (tail x)).vec⟫

theorem converge_at (M : Mean Key) (R : Run) (y : ℕ → Field Z) (t : ℤ) (g : Field Z) :
    Tendsto (fun j => gram M (L.forward t (L.starAvg (R.atI j) (y j))) g)
      along (𝓝 (gram (R.law M) (L.aux y t) (embed g))) := by
  have h : Bnd (L.pairing y t g) := ⟨1,fun _ => Disk.ip_bound _ _⟩
  have he := R.shift_law M h t
  unfold gram
  change Tendsto _ _ (𝓝 ((R.law M).E (fun x => L.pairing y t g (Run.drift t x))))
  rw [he]
  apply (R.law_limit M h).congr'
  apply Eventually.of_forall
  intro j
  change _ = gram M (L.forward t (L.starAvg (R.atI j) (y j))) g
  rw [L.dual,starAvg,gram_blend]
  apply congrArg (R.atI j).avg; funext n
  exact L.dual M t (L.back n (y j)) g

end Move
end Walsh

end Katznelson.Lifting.Averaging
end
