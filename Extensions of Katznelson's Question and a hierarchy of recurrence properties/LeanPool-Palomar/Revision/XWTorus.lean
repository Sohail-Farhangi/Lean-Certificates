module
public import Revision.XWJoint
public import Revision.XWReturn
public import Revision.XWEquality

/-! Jointly intersective integer polynomials approach zero simultaneously along an arbitrary finite torus rotation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory

open UnitAddTorus

theorem torus {I J : Type} [Fintype I] [Fintype J] {p : I → Polynomial ℤ}
    (hp : Across (values p)) (a : (I → ℤ) →+ UnitAddTorus J)
    {U : Set (UnitAddTorus J)} (hu : IsOpen U) (h₀ : 0 ∈ U) :
    ∃ n, a (values p n) ∈ U := by
  obtain ⟨Y,τ,c,met,S,x,P,hd,he⟩ := realize (a ∘ values p)
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let F (w : J → ℤ) : C(Y,UnitAddCircle) := ⟨angle w ∘ P,(cont_angle w).comp P.continuous⟩
  obtain ⟨ν,hν⟩ := joint hp hd F (fun w => (angle w).comp a)
    (fun w => funext fun n => congrArg (angle w) (he n))
  obtain ⟨z,hz⟩ := point (ν : Measure Y)
  let Q : C(Y,UnitAddTorus J) := ⟨fun y => P y - P z,P.continuous.sub continuous_const⟩
  have eq := same (ν : Measure Y) P Q (by
    intro w
    simp only [fourier_eq]
    change _ = ∫ y, e (angle w (P y - P z)) ∂(ν : Measure Y)
    simp only [map_sub]
    exact (translate hz (hν w)).symm)
  obtain ⟨y,hy⟩ := back hz P Q eq hu (by change P z - P z ∈ U; rwa [sub_self])
  obtain ⟨n,hn⟩ := hd.exists_mem_open (hu.preimage P.continuous) ⟨y,hy⟩
  exact ⟨n,show (a ∘ values p) n ∈ U by rw [← he n]; exact hn⟩


end Katznelson.Lifting.Averaging.Phase
end
