module
public import Revision.UMPower

/-! Compactness gives only finitely many classes of any bounded order. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability

variable {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
    {A : Register} (P : Pack A K)

def CentralNear : Prop := ∀ᶠ y in 𝓝 (1 : Array A K), y ∈ L P →
  ∃ z ∈ L P, Centers (A:=A) z ∧ Rel P y z

def NoTorsionNear (m : ℕ) : Prop := ∀ᶠ y in 𝓝 (1 : Array A K), y ∈ L P →
  y^m ∈ P.H → y ∈ P.H

theorem finite_classes (hc : CentralNear P) {m : ℕ} (ht : NoTorsionNear P m) :
    ∃ S : Set (Array A K), S.Finite ∧ ∀ y ∈ L P, y^m ∈ P.H → ∃ z ∈ S, Rel P y z := by
  let T : Set (Array A K) := {x | x ∈ L P ∧ x^m ∈ P.H}
  have hT : IsCompact T := ((closed_L P).inter (P.closed.preimage
    (show Continuous (fun x : Array A K => x^m) from continuous_id.pow _))).isCompact
  let U (x : Array A K) := {y | y ∈ T → Rel P y x}

  have hn (x : Array A K) (hx : x ∈ T) : U x ∈ 𝓝 x := by
    have hg : Tendsto (fun y => y*x⁻¹) (𝓝 x) (𝓝 1) := by
      simpa only [id_eq,mul_inv_cancel] using! (tendsto_id (x:=𝓝 x)).mul (tendsto_const_nhds (x:=x⁻¹))
    filter_upwards [hg.eventually hc,hg.eventually ht] with y hy hy' h
    have hh := (L P).mul_mem h.1 ((L P).inv_mem hx.1)
    obtain ⟨z,hz,hc',he⟩ := hy hh
    exact hy' hh (torsion_diff hx.1 hx.2 h.2 hz hc' he)
  obtain ⟨S,_,hs⟩ := hT.elim_nhds_subcover U hn
  refine ⟨↑S,S.finite_toSet,fun y hy hy' => ?_⟩
  obtain ⟨z,hz,he⟩ := Set.mem_iUnion₂.mp (hs (show y ∈ T from ⟨hy,hy'⟩))
  exact ⟨z,hz,he ⟨hy,hy'⟩⟩

end Stability

end RegisterAction

end Katznelson.Lifting
end
