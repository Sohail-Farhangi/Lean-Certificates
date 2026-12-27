module
public import Revision.ZABAlgebra
public import Revision.ZMaximal

/-! Descending induction on the degree stabilizers; only the two commuting origin transformations need a stationary finite-rank test. -/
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
theorem origin (h : Letter Y (F.group i 0) x) : Letter Y (F.group 0 0) x := by
  obtain ⟨P,hx⟩ := h
  have hs : F.group 0 0 ⊆ F.group i 0 := restrict (by omega) (by simp)
  exact ⟨⟨P.I,P.finite,P.u,P.frame,P.comm.1,fun g hg => P.comm.2 g (hs hg)⟩,hx⟩

theorem captured {T : Set R} (hm : Maximal (Admits φ (F.group d 0) T) Y.S)
    (hr : ∀ g ∈ F.group d 0, Respect Y g)
    (hl : ∀ x, Letter Y (F.group 0 0) x → Shields φ T x)
    (hd : ∀ x, (∀ᶠ n : ℤ in atTop, φ.m (F.move 0 n x * x) = 0) → Shields φ T x)
    (hi : i ≤ d) (hp : p.natDegree ≤ d+1) (hx : Letter Y (F.group i p) x) : x ∈ Y.S := by
  suffices hc : ∀ k i : ℕ, i+k = d → ∀ p : Poly, p.natDegree ≤ d+1 →
      ∀ x : R, Letter Y (F.group i p) x → x ∈ Y.S from hc (d-i) i (by omega) p hp x hx
  intro k
  induction k with
  | zero =>
    intro i hi p hp x hx
    have s : F.Stage Y i d := ⟨by omega,hr,fun h => (by omega)⟩
    exact s.captures hm (fun _ h => hl _ (origin h)) hd hp hx
  | succ k ih =>
    intro i hi p hp x hx
    have s : F.Stage Y i d := by
      refine ⟨by omega,hr,?_⟩
      intro _ a ha P hP
      apply eq_bot_iff.mpr
      intro u hu
      have he := Y.fix u (ih (i+1) (by omega) a ha u ⟨P,hu⟩)
      rw [Submodule.mem_bot,← he,hP _ hu]
    exact s.captures hm (fun _ h => hl _ (origin h)) hd hp hx
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
