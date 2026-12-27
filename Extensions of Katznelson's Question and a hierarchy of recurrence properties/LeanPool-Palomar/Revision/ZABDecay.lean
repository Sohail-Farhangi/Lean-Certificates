module
public import Revision.ZABFixed

/-! Autocorrelation of a separated product, allowing any multiplier finite over the pivot. -/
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
theorem Stage.decay (s : F.Stage Y i d) (h : F.Bunch Y i Q z) (hw : Within d Q)
    (hne : Q.Nonempty) (hq : q.natDegree ≤ d+1) (hf : Fresh i q Q)
    (hx : Letter Y (F.group i q) x) :
    ∀ᶠ n : ℤ in atTop, φ.m (F.move q n (x*z) * (x*z)) = 0 := by
  filter_upwards [h.couple s hw hq hf] with n hn
  obtain ⟨W,hW,ht,hb⟩ := hn
  have hy : Letter Y (F.group i q) (F.move q n x) := by
    obtain ⟨P,hP⟩ := hx
    exact ⟨P,P.move (F.move_mem i q n) x hP⟩
  have hc := s.test hb (ht.within hw hq) (hne.mono hW) hq (ht.fresh hf)
    (hy.mul (F.ergodic _ _) (s.stable hq) hx)
  rw [map_mul (F.move q n),mul_mul_mul_comm,← Y.total,hc,map_zero]

theorem Stage.alone (s : F.Stage Y i d) (h : F.Bunch Y i Q z) (hw : Within d Q)
    (hne : Q.Nonempty) (hq : q.natDegree ≤ d+1) (hf : Fresh i q Q) :
    ∀ᶠ n : ℤ in atTop, φ.m (F.move q n z * z) = 0 := by
  simpa only [one_mul] using s.decay h hw hne hq hf
    (Letter.from_base (s.stable hq) Y.S.one_mem)
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
