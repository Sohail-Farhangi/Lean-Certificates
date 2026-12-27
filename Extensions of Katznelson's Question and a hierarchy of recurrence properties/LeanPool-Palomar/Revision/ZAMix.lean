module
public import Revision.ZAPass
public import Revision.ZRich

/-! The nearest distinct labels yield eventual exact conditional orthogonality at the current grade. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
namespace Drift
variable (F : Drift φ) {Y : Base φ} {p q r : Poly} {i j : ℕ}
theorem decorrelate (h : (p-q).natDegree = i+2)
    (hy : ∀ a ∈ F.group (i+1) p, Respect Y a)
    (hp : PureBase Y (F.group (i+1) p))
    {x y : R} (hx : Letter Y (F.group i p) x) (hy' : Letter Y (F.group i p) y)
    (h0 : Y.e x = 0) (h1 : Y.e y = 0) :
    ∀ᶠ n : ℤ in atTop, Y.e (F.move q n x * y) = 0 := by
  have hs : Stable Y (F.group i p) := by
    rintro a ⟨u,t,hu,rfl⟩
    exact (hy _ ⟨u,t,hu.trans (Nat.le_succ _),rfl⟩).eqv
  have hg := F.move_near h.le 1
  obtain ⟨P,hd,hc,hx',hy''⟩ := Letter.rich (F.ergodic _ _) hs hx hy' h0 h1
  have ho := P.orthog (F.ergodic _ _) hs (hy _ hg) (F.normal hg) hc hd
  have hh : ∀ᶠ n : ℤ in atTop, Y.e ((F.move q 1 ^ n) x * y) = 0 := by
    refine (ho ?_).mono fun n hn => hn x hx' y hy''
    intro U k hU hk hm
    obtain ⟨c,hc,ha⟩ := F.oblique h hk
    rw [F.power] at hm
    exact pass U hy hp hU hc ha hm
  simpa only [F.power] using hh
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
