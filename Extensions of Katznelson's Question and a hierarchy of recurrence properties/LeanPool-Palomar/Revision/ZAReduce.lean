module
public import Revision.ZAMix
public import Revision.ZBessel
public import Revision.ZWidely

/-! Removing a pivot from a nonvanishing relative moment. -/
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
theorem reduce (hy : ∀ a ∈ F.group i p, Respect Y a)
    {x z : R} (hx : Letter Y (F.group i p) x) (hz : Y.e (z*x) ≠ 0) :
    ∃ᶠ n : ℤ in atTop, Y.e (F.move p n z * z) ≠ 0 := by
  by_contra! ho
  have h : ∀ᶠ n : ℤ in atTop, Y.e ((F.move p 1 ^ n) z * z) = 0 := by
    simpa only [F.power] using ho
  obtain ⟨b,hb⟩ := widely (hy _ (F.move_mem i p 1)) h
  obtain ⟨P,hx⟩ := hx
  have hm (n : ℕ) : F.move p 1 ^ b n ∈ F.group i p := by
    rw [F.power]; exact F.move_mem _ _ _
  exact hz (P.vanish (P.bessel z _ hm (fun i => hy _ (hm i)) hb) hx)
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
