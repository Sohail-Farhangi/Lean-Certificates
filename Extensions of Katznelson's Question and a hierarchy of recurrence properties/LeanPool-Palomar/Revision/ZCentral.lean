module
public import Revision.ZTile

/-! Invariance of the base and its orthogonal complement under every symmetric local operator. -/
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

namespace Local
variable {P : Module.End ℝ R}

theorem base (he : Transitive φ H) (h : Local Y H P) {x : R} (hx : x ∈ Y.S) :
    P x ∈ Y.S := by
  have h1 : P 1 = algebraMap ℝ R (φ.m (P 1)) :=
    he _ (fun g hg => by rw [← h.2 g hg,map_one])
  have hp := h.1 x hx 1
  rw [mul_one,h1] at hp
  rw [hp]
  exact Y.S.mul_mem hx (Y.S.algebraMap_mem _)

theorem centered (he : Transitive φ H) (h : Local Y H P) (hs : Symmetric φ P) {x : R}
    (hx : Y.e x = 0) : Y.e (P x) = 0 := by
  apply (Y.trivial_iff _).mpr
  exact fun c hc => (hs x c).trans ((Y.trivial_iff _).mp hx (P c) (base he h hc))

theorem comm_base (he : Transitive φ H) (h : Local Y H P) (hs : Symmetric φ P) (x : R) :
    Y.e (P x) = P (Y.e x) := by
  have hz := centered he h hs (x:=x-Y.e x) (by rw [map_sub,Y.idemp,sub_self])
  rwa [map_sub,map_sub,Y.fix _ (base he h (Y.mem _)),sub_eq_zero] at hz

theorem e (hs : Stable Y H) : Local Y H Y.e :=
  ⟨Y.pull,fun g hg _ => (hs g hg _).symm⟩

theorem subtract (hs : Stable Y H) : Local Y H (LinearMap.id - Y.e) :=
  (show Local Y H (LinearMap.id : Module.End ℝ R) from
    ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩).sub (e hs)
end Local

end Katznelson.Lifting.Averaging.ZeroMean
end
