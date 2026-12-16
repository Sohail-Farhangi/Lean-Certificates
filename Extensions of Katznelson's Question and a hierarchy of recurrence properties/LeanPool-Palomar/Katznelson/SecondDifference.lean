module
public import Katznelson.SyndeticBlocks
public import Katznelson.RotationTest

/-! Section 3: removing the exceptional set by passing to the second difference. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open Rotations

theorem along_open {X : Type} [TopologicalSpace X] [CompactSpace X]
    (T : System X) (h : T.Minimal) {V : Set X} (ho : IsOpen V) (hn : V.Nonempty) (x : X) :
    Syndetic {n : ℤ | T n x ∈ V} := by
  obtain ⟨F,hF⟩ := System.finite_cover h ho hn
  refine ⟨F,fun t => ?_⟩
  obtain ⟨j,hj,hv⟩ := hF (T t x)
  exact ⟨j,hj,show T (t+j) x ∈ V by rw [add_comm,T.add]; exact hv⟩

theorem syndetic_box (B : Box) : Syndetic B.region := by
  let U := {x : carrier B.α | ‖x.val‖ < B.ε}
  have ho : IsOpen U := isOpen_lt continuous_subtype_val.norm continuous_const
  have hn : U.Nonempty :=
    ⟨0,by change ‖(0 : Fin B.d → Torus)‖ < B.ε; rw [norm_zero]; exact B.rad⟩
  have hc : CompactSpace (carrier B.α) := Rotations.compact _
  have he : B.region = {n : ℤ | byStep (generator B.α) n 0 ∈ U} := by
    ext n
    change (∀ i, ‖n • B.α i‖ < B.ε) ↔ ‖(n • generator B.α + 0).val‖ < B.ε
    rw [add_zero,AddSubgroup.coe_zsmul,pi_norm_lt_iff B.rad]
    rfl
  rw [he]
  exact along_open _ (dense_minimal (generates _)) ho hn _

theorem second_difference {A : Set ℤ} (h : Positive A) :
    ∃ B : Box, B.region ⊆ Diff (Diff A) := by
  obtain ⟨B,hb⟩ := folner h
  let C : Box := {B with ε := B.ε/2,rad := half_pos B.rad}
  have sub : C.region ⊆ B.region := fun _ h i =>
    lt_trans (h i) (half_lt_self B.rad)
  refine ⟨C,fun t ht => ?_⟩
  obtain ⟨b,hc,hx,hy⟩ := keep_pair (positive_syndetic (syndetic_box C)) hb t
  have hz : b+t ∈ B.region := by
    intro i
    rw [add_smul]
    exact (norm_add_le _ _).trans_lt
      ((add_lt_add (hc i) (ht i)).trans_eq (add_halves B.ε))
  exact ⟨b,by_contra fun h₀ => hx ⟨sub hc,h₀⟩,by_contra fun h₀ => hy ⟨hz,h₀⟩⟩

end Katznelson.Paper
end
