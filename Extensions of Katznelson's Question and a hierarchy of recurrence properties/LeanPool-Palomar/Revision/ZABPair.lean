module
public import Revision.ZABStage

/-! An original and a shifted letter can be combined without leaving the centered class at adjacent degree. -/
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
theorem Stage.pair (s : F.Stage Y i d) (hp : p.natDegree ≤ d+1)
    (hq : q.natDegree ≤ d+1) (h : (p-q).natDegree = i+2) (hx : F.Lit Y i p x) :
    ∀ᶠ n : ℤ in atTop, F.Lit Y i p (F.move q n x * x) := by
  have hd : i < d := by have := minus hp hq; omega
  have hr : ∀ a ∈ F.group (i+1) p, Respect Y a :=
    fun _ ha => s.respect _ (restrict hd hp ha)
  have ho := F.decorrelate h hr (s.high hd p hp) hx.1 hx.1 hx.2 hx.2
  filter_upwards [ho] with n hn
  have hy := (s.spin_lit hq hx n).1
  rw [F.same (p:=spin q n p) (q:=p) (lower n h.le)] at hy
  exact ⟨Letter.mul (F.ergodic i p) (s.stable hp) hy hx.1,hn⟩
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
