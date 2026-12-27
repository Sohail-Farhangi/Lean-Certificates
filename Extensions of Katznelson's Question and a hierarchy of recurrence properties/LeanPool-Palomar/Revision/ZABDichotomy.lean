module
public import Revision.ZABDecay
public import Revision.ZABSplit
public import Revision.ZABBundle

/-! At every grade, a product is finite over the pivot or has eventually zero correlation there. -/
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
theorem Stage.dichotomy (s : F.Stage Y i d) (h : z ∈ F.atoms Y i d)
    (hp : p.natDegree ≤ d+1) :
    Letter Y (F.group i p) z ∨ ∀ᶠ n : ℤ in atTop, φ.m (F.move p n z * z) = 0 := by
  obtain ⟨Q,hw,h⟩ := h
  by_cases hf : Fresh i p Q
  · rcases Q.eq_empty_or_nonempty with rfl|hne
    · exact Or.inl (Letter.from_base (s.stable hp) h.empty)
    exact Or.inr (s.alone h hw hne hp hf)
  obtain ⟨W,x,y,hw',hf',hb,hx,rfl⟩ := h.split hw hf
  rcases W.eq_empty_or_nonempty with rfl|hne
  · exact Or.inl (hx.mul (F.ergodic _ _) (s.stable hp)
      (Letter.from_base (s.stable hp) hb.empty))
  exact Or.inr (s.decay hb hw' hne hp hf' hx)
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
