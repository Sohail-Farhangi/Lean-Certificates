module
public import Revision.XOCover
public import Revision.Lift

/-! The obstruction for a central involution follows by pulling the cover back along the map of Lemma 11.3. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised.Antipodes
open Finset
open Set Filter Topology Function
open TopologicalSpace

open scoped Quaternion
open Cubical Spin

open CentralShift
open scoped Matrix.Norms.L2Operator

theorem central {I : Type} (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (c : ∀ i, SU (q i)) (hc : ∀ g, c*g = g*c) (he : c^2 = 1)
    (U : Fin 4 → Set (∀ i, SU (q i))) (hu : ∀ i, IsOpen (U i))
    (hh : ∀ g, ∃ i, g ∈ U i) : ∃ i, ∃ g ∈ U i, c*g ∈ U i := by
  obtain ⟨f,hf,hr,_⟩ := lemma11_3 q hq c hc le_rfl he
  obtain ⟨i,x,hx,hy⟩ := remark11_2 (fun i => f ⁻¹' U i) (fun i => (hu i).preimage hf)
    (fun x => hh (f x))
  exact ⟨i,f x,hx,by rw [← hr]; exact hy⟩


end Katznelson.Revised.Antipodes
end
