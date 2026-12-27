module
public import Revision.ASpecific
public import Revision.XSPlacement

/-! The supremum in Section 21 is attained, even when all coordinates enter the test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

open ZeroCase Sampler
variable {X : Set Ω} (C : ZeroCase.Record X)

def deviation (_C : ZeroCase.Record X) (v : ℤ) : ℝ :=
  sSup (Set.range fun z : X × ℤ => dist (z.1.val (z.2+v)) (z.1.val z.2))

theorem deviation_max (v : ℤ) :
    (∃ x ∈ X, deviation C v = dist (x v) (x 0)) ∧
    ∀ x ∈ X, ∀ i : ℤ, dist (x (i+v)) (x i) ≤ deviation C v := by
  obtain ⟨x,hx,hm⟩ := C.closed.isCompact.exists_isMaxOn C.nonempty
    (((continuous_apply v).dist (continuous_apply 0)).continuousOn)
  have hu (y : Ω) (hy : y ∈ X) (i : ℤ) : dist (y (i+v)) (y i) ≤ dist (x v) (x 0) := by
    have h : dist (y (v+i)) (y (0+i)) ≤ dist (x v) (x 0) := hm (C.inv i hy)
    rwa [zero_add,add_comm v] at h
  have e : deviation C v = dist (x v) (x 0) := by
    apply IsGreatest.csSup_eq
    constructor
    · exact ⟨(⟨x,hx⟩,0),by simp⟩
    rintro _ ⟨z,rfl⟩
    exact hu z.1 z.1.property z.2
  exact ⟨⟨x,hx,e⟩,fun y hy i => (hu y hy i).trans e.ge⟩

theorem deviation_add (v w : ℤ) : deviation C (v+w) ≤ deviation C v + deviation C w := by
  obtain ⟨x,hx,he⟩ := (deviation_max C (v+w)).1
  rw [he,add_comm (deviation C v)]
  have h := (deviation_max C v).2 x hx 0
  rw [zero_add] at h
  exact (dist_triangle _ (x v) _).trans (add_le_add ((deviation_max C w).2 x hx v) h)

theorem returns_exact (r : ℕ) (v : ℤ) :
    v ∈ returns C r ↔ (r:ℤ)+1 ≤ v ∧ deviation C v < (1/2:ℝ)^(r+3) := by
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := (deviation_max C v).1
    rw [e]
    have hx' := h ⟨x,hx⟩ 0
    rw [zero_add] at hx'
    exact hx'
  exact fun h x i => ((deviation_max C v).2 x x.property i).trans_lt h


end Katznelson.Lifting.Averaging
end
