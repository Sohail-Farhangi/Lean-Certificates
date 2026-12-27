module
public import Revision.Motion
public import Revision.TheoremA

/-! The full homeomorphism group as a closed subspace of a product of function spaces. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull.Motion
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion


variable {Y : Type} [TopologicalSpace Y]

@[simp] theorem prod_home (g h : Motion Y) (x : Y) : (g*h).home x = g.home (h.home x) := rfl
@[simp] theorem id_home (x : Y) : (1 : Motion Y).home x = x := rfl
@[simp] theorem inv_home (g : Motion Y) : (g⁻¹).home = g.home.symm := rfl

theorem eq_of_home {g h : Motion Y} (e : ∀ x, g.home x = h.home x) : g = h :=
  Homeomorph.ext e

variable [CompactSpace Y] [T2Space Y]
theorem closed : IsClosedEmbedding (Motion.join (Y := Y)) := by
  let I := ContinuousMap.id Y
  have he : Set.range (Motion.join (Y := Y)) =
      {p : C(Y,Y) × C(Y,Y) | p.1.comp p.2 = I} ∩ {p | p.2.comp p.1 = I} := by
    ext ⟨f,g⟩
    constructor
    · rintro ⟨h,he⟩
      rw [← he]
      exact ⟨ContinuousMap.ext (fun y => h.home.apply_symm_apply y),
        ContinuousMap.ext (fun y => h.home.symm_apply_apply y)⟩
    rintro ⟨h,k⟩
    exact ⟨(⟨⟨f,g,DFunLike.congr_fun k,DFunLike.congr_fun h⟩,f.continuous,g.continuous⟩ : Y ≃ₜ Y),rfl⟩
  refine ⟨emb,?_⟩
  rw [he]
  exact (isClosed_eq (continuous_fst.compCM continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_snd.compCM continuous_fst) continuous_const)

instance complete [MetrizableSpace Y] : IsCompletelyMetrizableSpace (Motion Y) := by
  let _ := metrizableSpaceMetric Y
  exact closed.IsCompletelyMetrizableSpace

theorem eval_cont {X : Type} [TopologicalSpace X] {g : X → Motion Y} {x : X → Y}
    (hg : Continuous g) (hx : Continuous x) : Continuous fun t => (g t).home (x t) :=
  (emb.continuous.comp hg).fst.eval hx

end Katznelson.Hull.Motion
end
