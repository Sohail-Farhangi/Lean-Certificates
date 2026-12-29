module
public import Covers.CompareMoves

/-! The two uniform tests and vanishing lag error, on every integer translate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

open Gears.UnitAt

theorem two_tests (x : D.X) (n : ℤ) :
    (∀ a d : Jump D.P D.A, a.Next d →
      Split B.C (B.reading x n) (B.reading x (n + (B.labels.num a - B.labels.num d)))) ∧
    (∀ s : Jump D.P D.A, s.bit = false →
      First B.C (B.reading x n) (B.reading x (n + B.labels.num s))) ∧
    dist (B.reading x n) (B.reading x (n+1)) < B.C.ε ∧
    (∀ i, dist (B.reading x (n + B.labels.L i))
      (D.eye ((D.L.ray (i+1) (lone i)).home (B.flow n x))) < tol (B.C.ε/32) i) := by
  have shift (j : ℤ) : B.reading x (n+j) = B.reading (B.flow n x) j := by
    change D.eye (B.flow (n+j) x) = D.eye (B.flow j (B.flow n x))
    rw [add_comm,System.add]
  refine ⟨?_,?_,?_,?_⟩
  · intro a d h
    rw [shift]
    exact B.separate h _
  · intro s hs
    rw [shift]
    exact B.first s hs _
  · rw [shift]
    exact B.comparisons.2.2.1 _
  intro i
  rw [shift]
  exact (B.ok.lag i).close _

theorem vanishing : Tendsto (tol (B.C.ε/32)) atTop (𝓝 0) := tol_vanish _

end Katznelson.Eleven.Tempo
end
