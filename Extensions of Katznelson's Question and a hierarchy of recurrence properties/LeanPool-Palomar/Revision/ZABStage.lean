module
public import Revision.ZABunch
public import Revision.ZAPGeometry

/-! The hypotheses of one descending step: an invariant factor, and absence of new compact functions at the next grade. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
open Branch
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
namespace Drift
variable (F : Drift φ) {Y : Base φ} {p q r : Poly} {i j : ℕ}
variable {F} {d : ℕ} {Q W : Set Poly} {x y z : R}
structure Stage (F : Drift φ) (Y : Base φ) (i d : ℕ) : Prop where
  le : i ≤ d
  respect : ∀ g ∈ F.group d 0, Respect Y g
  high : i < d → ∀ p : Poly, p.natDegree ≤ d+1 → PureBase Y (F.group (i+1) p)

theorem restrict (hd : i ≤ d) (hp : p.natDegree ≤ d+1) :
    F.group i p ⊆ F.group d 0 := by
  rw [← F.same (p:=p) (q:=0) (i:=d) (by simpa using hp)]
  rintro g ⟨u,t,h,rfl⟩
  exact ⟨_,_,h.trans hd,rfl⟩

namespace Stage
variable (s : F.Stage Y i d)
include s
theorem member (hp : p.natDegree ≤ d+1) :
    ∀ a ∈ F.group i p, Respect Y a :=
  fun _ ha => s.respect _ (restrict s.le hp ha)
theorem stable (hp : p.natDegree ≤ d+1) : Stable Y (F.group i p) :=
  fun _ ha => (s.member hp _ ha).eqv

theorem spin_lit (hq : q.natDegree ≤ d+1) (h : F.Lit Y i p x) (n : ℤ) :
    F.Lit Y i (spin q n p) (F.move q n x) := by
  have hr := s.member hq _ (F.move_mem i q n)
  have ht : Transports (F.move q n) (F.group i p) (F.group i (spin q n p)) := by
    unfold move spin
    rw [map_sub,show q + (taylor n p - taylor n q) = q - taylor n q + taylor n p by abel]
    exact F.transports _ _ _ _
  exact ⟨h.1.shift hr ht, by rw [← hr.eqv,h.2,map_zero]⟩
end Stage
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
