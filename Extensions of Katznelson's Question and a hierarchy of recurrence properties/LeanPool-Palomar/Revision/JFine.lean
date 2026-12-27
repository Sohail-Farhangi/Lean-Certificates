module
public import Revision.JRun

/-! A continuous invariant relative pseudometric refines the equivalence. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [Fact (Drive.Distal T)]
namespace Kin
variable (A : Kin T)

structure Gauge (A : Kin T) where
  d : X → X → ℝ
  cont : ContinuousOn (Function.uncurry d) {z : X × X | A.r z.1 z.2}
  nn : ∀ x y, A.r x y → 0 ≤ d x y
  self : ∀ x, d x x = 0
  symm : ∀ x y, A.r x y → d x y = d y x
  triangle : ∀ x y z, A.r x y → A.r y z → d x z ≤ d x y + d y z
  iso : ∀ j x y, d (T j x) (T j y) = d x y
  sep : ∃ x y, A.r x y ∧ 0 < d x y
namespace Gauge
variable {A} (g : A.Gauge)

omit [CompactSpace X] [Fact (Drive.Distal T)] in
theorem closed : IsClosed {z : X × X | A.r z.1 z.2 ∧ g.d z.1 z.2 = 0} := by
  let C := {z : X × X | A.r z.1 z.2 ∧ g.d z.1 z.2 = 0}
  have h : closure C ⊆ {z : X × X | A.r z.1 z.2} :=
    closure_minimal (fun _ h => h.1) A.closed
  have ht : MapsTo (uncurry g.d) C {0} := fun _ h => h.2
  apply isClosed_of_closure_subset
  intro z hz
  have he := ht.closure_of_continuousOn (g.cont.mono h) hz
  rw [closure_singleton] at he
  exact ⟨h hz,he⟩

def fine : Kin T where
  r x y := A.r x y ∧ g.d x y = 0
  eqv := by
    refine ⟨fun x => ⟨A.eqv.refl _,g.self x⟩,fun {x y} h =>
      ⟨A.eqv.symm h.1,(g.symm _ _ h.1).symm.trans h.2⟩,?_⟩
    intro x y z hx hy
    have h := A.eqv.trans hx.1 hy.1
    exact ⟨h, le_antisymm ((g.triangle _ _ _ hx.1 hy.1).trans
      (by simp [hx.2,hy.2])) (g.nn _ _ h)⟩
  closed := g.closed
  keep i x y h := ⟨A.keep i x y h.1,(g.iso i x y).trans h.2⟩

omit [CompactSpace X] [Fact (Drive.Distal T)] in
theorem same_cost {x y x' y' : X} (h : A.r x y) (hx : g.fine.r x x') (hy : g.fine.r y y') :
    g.d x y = g.d x' y' := by
  have ht := g.triangle x x' y hx.1 (A.eqv.trans (A.eqv.symm hx.1) h)
  have hu := g.triangle x' y y' (A.eqv.trans (A.eqv.symm hx.1) h) hy.1
  have hv := g.triangle x' y' y (A.eqv.trans (A.eqv.trans (A.eqv.symm hx.1) h) hy.1)
    (A.eqv.symm hy.1)
  have hw := g.triangle x' x y (A.eqv.symm hx.1) h
  linarith only [ht,hu,hv,hw,hx.2,hy.2,g.symm _ _ hx.1,g.symm _ _ hy.1]

end Gauge

end Kin

end Katznelson.Hull
end
