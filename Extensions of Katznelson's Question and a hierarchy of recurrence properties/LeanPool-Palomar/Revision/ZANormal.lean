module
public import Revision.ZAConj

/-! The stabilizers form a nested normal series. The next grade acts through a single integral coefficient. -/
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
theorem normal {g : Sym R} (hg : g ∈ F.group (i+1) p) :
    Transports g (F.group i p) (F.group i p) := by
  obtain ⟨u,t,h,rfl⟩ := hg
  have hh := F.transports i p u t
  rwa [F.same h] at hh

theorem move_near (h : (p-q).natDegree ≤ i+2) (t : ℤ) :
    F.move q t ∈ F.group (i+1) p := by
  have e : q - taylor t q + taylor t p - p = taylor t (p-q) - (p-q) := by
    rw [map_sub]; abel
  exact ⟨_,_,by rw [e]; exact difference h t,rfl⟩
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
