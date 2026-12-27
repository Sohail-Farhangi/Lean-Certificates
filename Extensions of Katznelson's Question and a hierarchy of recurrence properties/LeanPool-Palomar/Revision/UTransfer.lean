module
public import Revision.UAlign

/-! Control the transported multipliers on a finite window, uniformly on the positive success set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Cocycle
variable {K : Type} [TopologicalSpace K] [Group K] {Z : Process}
  (α : Cocycle Z K) (A : Register)

variable [IsTopologicalGroup K]
def twistBy (k : K) (x : Array A K) : Array A K := fun a => k * x a * k⁻¹

theorem gate (k : K) (x : Array A K) {U : Set (Array A K)}
    (hu : U ∈ 𝓝 (twistBy A k (normalize A x))) :
    ∃ (F : Set A.Row) (W : Set K) (V : Set (Array A K)), F.Finite ∧
      IsOpen W ∧ k ∈ W ∧ IsOpen V ∧ x ∈ V ∧
      ∀ (u v : Array A K) (b : K), (∀ i ∈ F, u i ∈ W) → b ∈ W → v ∈ V →
        (fun i => u i * normalize A v i * b⁻¹) ∈ U := by
  let g := fun a : Array A K × K × Array A K =>
    fun i => a.1 i * normalize A a.2.2 i * a.2.1⁻¹
  have hc : Continuous g := continuous_pi fun i =>
    (((continuous_apply i).comp continuous_fst).mul
      ((continuous_apply i).comp ((normalize_cont A).comp continuous_snd.snd))).mul
        continuous_snd.fst.inv
  obtain ⟨P,hp,Q,hq,h⟩ := mem_nhds_prod_iff.mp (hc.continuousAt (x:=((fun _ => k),k,x)) hu)
  obtain ⟨B,hb,C,hy,h'⟩ := mem_nhds_prod_iff.mp hq
  obtain ⟨F,W,hF,ho,hw,hs⟩ := uniform_box hp
  exact ⟨F,W ∩ interior B,interior C,hF,ho.inter isOpen_interior,
    ⟨hw,mem_interior_iff_mem_nhds.mpr hb⟩,isOpen_interior,mem_interior_iff_mem_nhds.mpr hy,
    fun u v b he hf hg => h (show (u,b,v) ∈ P ×ˢ Q from
      ⟨hs u (fun i hi => (he i hi).1),h' ⟨interior_subset hf.2,interior_subset hg⟩⟩)⟩

theorem transfer {x : Array A K} {k : K} {U : Set (Array A K)}
    (hu : U ∈ 𝓝 (twistBy A k (normalize A x))) {B : Set Z.Y} (_hb : Z.Pos B)
    {F : Set A.Row} (hf : F.Finite) :
    ∃ (H : Set A.Row) (W : Set K) (V : Set (Array A K)), H.Finite ∧
      IsOpen W ∧ k ∈ W ∧ IsOpen V ∧ x ∈ V ∧
      ∀ (D : Set Z.Y) (j : ℤ), (∀ z ∈ D, Z.R j z ∈ B ∧ α.C j z ∈ W) →
      ∀ t, α.Result A D H t V → α.Result A B F t U := by
  obtain ⟨G,W,V,hG,ho,hw,hv,hx,h⟩ := gate A k x hu
  refine ⟨F ∪ G,W,V,hf.union hG,ho,hw,hv,hx,?_⟩
  rintro D j hd t ⟨E,he,hs⟩
  refine ⟨Z.R (-j) ⁻¹' E,Z.pos_shift he (-j),fun y hy => ?_⟩
  let z := Z.R (-j) y
  have eq : y = Z.R j z := by simp [z,← Z.add,Z.zero]
  obtain ⟨hz,hh,h'⟩ := hs z hy
  rw [eq]
  refine ⟨(hd _ hz).1,fun i hi => ?_,?_⟩
  · rw [← Z.add,add_comm,Z.add]
    exact (hd _ (hh _ (.inl hi))).1
  have hr := h (fun i => α.C j (Z.R (A.time i t) z)) _ _ (fun i hi => (hd _ (hh _ (.inr hi))).2)
    (hd _ hz).2 h'
  rw [clean] at hr
  have hu' : α.sample A t (Z.R j z) = (fun i => α.C j (Z.R (A.time i t) z) * α.sample A t z i * (α.C j z)⁻¹) := funext fun _ => α.slide _ _ _
  rw [hu']; exact hr

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
