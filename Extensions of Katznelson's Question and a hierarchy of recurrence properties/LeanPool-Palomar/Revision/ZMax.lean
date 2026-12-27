module
public import Revision.ZRespect

/-! Maximal invariant algebras annihilating a given set; no closure of the initial chain is presumed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
def DenseOver (A : Subalgebra ℝ R) (Y : Base φ) :=
  A ≤ Y.S ∧ ∀ x ∈ Y.S, ∀ z, (∀ a ∈ A, φ.m (a*z) = 0) → φ.m (x*z) = 0

def HasBases (φ : State R) := ∀ A : Subalgebra ℝ R, ∃ Y : Base φ, DenseOver A Y

def Shields (φ : State R) (T : Set R) (x : R) := ∀ z ∈ T, φ.m (x*z) = 0

def Admits (φ : State R) (H : Acts R) (T : Set R) (A : Subalgebra ℝ R) :=
  (∀ x ∈ A, Shields φ T x) ∧ (∀ g ∈ H, ∀ x ∈ A, g x ∈ A)

variable {T : Set R}
theorem max_alg (H : Acts R) (ht : ∀ z ∈ T, φ.m z = 0) :
    ∃ A, Maximal (Admits φ H T) A := by
  let C : Set (Subalgebra ℝ R) := {A | Admits φ H T A}
  have h0 : (⊥ : Subalgebra ℝ R) ∈ C := by
    constructor
    · rintro _ ⟨c,rfl⟩ z hz
      change φ.m (algebraMap ℝ R c * z) = 0
      rw [← Algebra.smul_def,map_smul,ht z hz,smul_zero]
    rintro g _ _ ⟨c,rfl⟩
    exact ⟨c,(g.commutes c).symm⟩
  obtain ⟨A,_,ha⟩ := zorn_le_nonempty₀ C (by
    intro S hs hd B hb
    let U : Subalgebra ℝ R :=
      { carrier := {x | ∃ A ∈ S, x ∈ A}
        algebraMap_mem' := fun c => ⟨B,hb,B.algebraMap_mem c⟩
        add_mem' := by
          rintro x y ⟨P,hp,hx⟩ ⟨Q,hq,hy⟩
          obtain ⟨V,hv,hvp,hvq⟩ := hd.directedOn P hp Q hq
          exact ⟨V,hv,V.add_mem (hvp hx) (hvq hy)⟩
        mul_mem' := by
          rintro x y ⟨P,hp,hx⟩ ⟨Q,hq,hy⟩
          obtain ⟨V,hv,hvp,hvq⟩ := hd.directedOn P hp Q hq
          exact ⟨V,hv,V.mul_mem (hvp hx) (hvq hy)⟩ }
    refine ⟨U,?_,fun P hp x hx => ⟨P,hp,hx⟩⟩
    constructor
    · rintro x ⟨P,hp,hx⟩; exact (hs hp).1 _ hx
    rintro g hg x ⟨P,hp,hx⟩
    exact ⟨P,hp,(hs hp).2 _ hg _ hx⟩) ⊥ h0
  exact ⟨A,ha⟩

end Katznelson.Lifting.Averaging.ZeroMean
end
