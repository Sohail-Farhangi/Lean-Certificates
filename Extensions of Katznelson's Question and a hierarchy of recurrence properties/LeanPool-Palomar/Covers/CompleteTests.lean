module
public import Covers.BatchTests
public import Covers.SignedRay

/-! The two tests on arbitrarily long finite prefixes, with one displacement vector for the whole batch. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

open Gears.UnitAt

/-- Every finite set of records and every initial segment of lags can be
tested at once on a finite prefix. One and the same finite motion works at
every larger cutoff. The computation reads the compatible terminal state
but no control coordinates at or above the cutoff. -/
theorem finite_comparison (F : Finset (Jump D.P D.A)) (k : ℕ) :
    ∃ (N : ℕ) (a : Deck), FiniteAt N a ∧ k ≤ N ∧ ∀ m ≥ N, B.Checks F k (D.L.ray m a) ∧
      ∀ x : D.X, ∀ j : ℤ, report (D.L.ray m a) x j =
        framed (see (D.L.go m 0 (cut m (j • a) + D.base x,D.row x))) := by
  obtain ⟨g,hg,h⟩ := mem_closure_iff_nhds.mp B.E.approx _
    (show {g | B.Checks F k g} ∈ 𝓝 B.T from B.tested_near F k)
  obtain ⟨n,a,ha,rfl⟩ := h
  refine ⟨n+k,a,fun i hi => ha i (by omega),by omega,?_⟩
  intro m hm
  have hb : FiniteAt m a := fun i hi => ha i (by omega)
  constructor
  · rw [D.L.ray_eq hb,D.L.same hb ha rfl]
    exact hg
  intro x j
  exact congrArg (fun z : State S => framed (see z)) (D.L.prefix_value m a x j)

end Katznelson.Eleven.Tempo
end
