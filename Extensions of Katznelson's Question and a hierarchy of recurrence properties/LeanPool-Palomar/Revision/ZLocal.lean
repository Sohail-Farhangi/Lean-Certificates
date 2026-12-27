module
public import Revision.ZRule

/-! The local commutant: equivariant maps linear over the base preserve each solution space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Stable (Y : Base φ) (H : Acts R) := ∀ g ∈ H, ∀ x, g (Y.e x) = Y.e (g x)
def Local (Y : Base φ) (H : Acts R) (L : R →ₗ[ℝ] R) :=
  (∀ c ∈ Y.S, ∀ x, L (c*x) = c * L x) ∧ (∀ g ∈ H, ∀ x, L (g x) = g (L x))
def Symmetric (φ : State R) (L : R →ₗ[ℝ] R) := ∀ x y, φ.m (L x * y) = φ.m (x * L y)

namespace Local
variable {L M : R →ₗ[ℝ] R}

theorem vec (h : Local Y H L) (A : Matrix ι ι R) (ha : ∀ i j, A i j ∈ Y.S) (u : ι → R) :
    L ∘ (A *ᵥ u) = A *ᵥ (L ∘ u) := by
  ext i
  simp only [Function.comp_apply,mulVec,dotProduct,map_sum,h.1 _ (ha _ _)]

theorem preserve (h : Local Y H L) {A : Rule Y H ι} {u : ι → R} (hu : u ∈ A.sol) :
    L ∘ u ∈ A.sol := by
  intro g hg
  have he : g ∘ L ∘ u = L ∘ g ∘ u := funext fun _ => (h.2 g hg _).symm
  rw [he]
  exact ⟨(congrArg (fun v => L ∘ v) (hu g hg).1).trans
      (h.vec _ (A.coeff g hg) _),
    (congrArg (fun v => L ∘ v) (hu g hg).2).trans
      (h.vec _ (fun i j => A.coeff g hg j i) _)⟩

theorem sub (hl : Local Y H L) (hm : Local Y H M) : Local Y H (L-M) :=
  ⟨fun c hc x => by simp [hl.1 c hc,hm.1 c hc,mul_sub],
    fun g hg x => by simp [hl.2 _ hg,hm.2 _ hg]⟩

theorem comp (hl : Local Y H L) (hm : Local Y H M) : Local Y H (L.comp M) :=
  ⟨fun c hc x => by simp [hl.1 c hc,hm.1 c hc],
    fun g hg x => by simp [hl.2 _ hg,hm.2 _ hg]⟩
end Local

end Katznelson.Lifting.Averaging.ZeroMean
end
