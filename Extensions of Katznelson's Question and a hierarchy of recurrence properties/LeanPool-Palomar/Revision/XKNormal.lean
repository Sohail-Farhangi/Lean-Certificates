module
public import Revision.XKCubes
public import Revision.XKDelta

/-! The subgroups supported on faces are normal in larger face groups. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G I : Type} [Group G] [TopologicalSpace G] [Fintype I] [DecidableEq I]
    (S : Tower G) (r : ℕ)

theorem shrunken {H L : Type} [Group H] (A : L → Subgroup H)
    {D : Finset L} (p : L → Prop) [DecidablePred p] :
    deck A (D.filter p) ≤ deck A D := by
  apply deck_le
  intro l hl
  exact inside_deck A (Finset.mem_filter.mp hl).1

theorem normal_face (F F' : Finset I) (h : F ⊆ F') :
    cube S r F ≤ Subgroup.normalizer (cube S r F') := by
  apply deck_le
  intro i hi
  apply normal_test
  intro a ha
  suffices h' : cube S r F' ≤ (cube S r F').comap (MulAut.conj a).toMonoidHom from
    fun _ hy => h' hy
  apply deck_le
  intro j hj b hb
  have h' : bracket a b ∈ cube S r F' := by
    have hv := cross_weight S r hi hj ha hb
    rw [Finset.union_eq_right.mpr h] at hv
    exact shrunken (cubePiece S) (D := indices S r F') (fun l => i.1 < l.1) hv
  have hb' : b ∈ cube S r F' := inside_deck (cubePiece S) hj hb
  change a * b * a⁻¹ ∈ cube S r F'
  simpa [bracket,mul_assoc] using (cube S r F').mul_mem h' hb'


end Katznelson.RightGroup
end
