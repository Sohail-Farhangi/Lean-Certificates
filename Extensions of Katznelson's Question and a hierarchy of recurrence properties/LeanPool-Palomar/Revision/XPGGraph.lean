module
public import Revision.XPGIsometry
public import Revision.DGPair

/-! The two-graph lemma with the literal Euclidean error and both central translation labels. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Tower Spin
open scoped Matrix.Norms.L2Operator

open DualGraph
theorem printed14_1 {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A B : Network q) (f : A.L.G × B.L.G → CS 2), Continuous f ∧
      ∀ a b, A.E a b → ∀ u v, B.E u v → ∀ x y,
        ‖c2 (f (A.step a b * x,B.step u v * y)) - ch 1 (root m) • c2 (f (x,y))‖ < δ := by
  obtain ⟨A,B,f,hf,h⟩ := lemma14_1 hq hm hδ
  exact ⟨A,B,asPair ∘ f,asPair_cont.comp hf,fun a b ha u v hb x y =>
    (dist_rot _ _ _).trans_lt (h a b ha u v hb x y)⟩

theorem central_control {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    {g : Spin → K} (hg : Continuous g) {m : ℕ} {c : K}
    (he : ∀ x, g (rot (root m)*x) = c * g x) {U : Set K} (hu : U ∈ 𝓝 c) :
    ∃ δ > (0:ℝ), ∀ x y : Spin, dist x (rot (root m)*y) < δ → g x * (g y)⁻¹ ∈ U := by
  obtain ⟨W,hw,ho,hh⟩ := mem_nhds_iff.mp hu
  let E := {p : Spin × Spin | g p.1 * (g p.2)⁻¹ ∉ W}
  let d := fun p : Spin × Spin => dist p.1 (rot (root m)*p.2)
  have hE : IsCompact E := (ho.isClosed_compl.preimage
    ((hg.comp continuous_fst).mul (hg.comp continuous_snd).inv)).isCompact
  by_cases hn : E.Nonempty
  · obtain ⟨⟨x,y⟩,hxy,hd⟩ := hE.exists_isMinOn hn
      (show Continuous d from continuous_fst.dist (continuous_const.mul continuous_snd)).continuousOn
    refine ⟨d (x,y),dist_pos.mpr ?_,fun u v h => hw (Classical.byContradiction fun h' => h.not_ge
      (hd (show (u,v) ∈ E from h')))⟩
    intro e
    change x = rot (root m)*y at e
    exact hxy (by simpa only [e,he,mul_inv_cancel_right] using hh)
  exact ⟨1,one_pos,fun u v _ => hw (Classical.byContradiction fun h => hn ⟨(u,v),h⟩)⟩



theorem equation14_3 {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    {I : Type} (s : I → ℕ) (hs : ∀ i, 2 ≤ s i)
    (c : ∀ i, SU (s i)) (hc : ∀ g, c*g = g*c) (he : c^m = 1)
    {U : Set (∀ i, SU (s i))} (hu : U ∈ 𝓝 c) :
    ∃ (A B : Network q) (f : A.L.G × B.L.G → (∀ i, SU (s i))), Continuous f ∧
      ∀ a b, A.E a b → ∀ u v, B.E u v → ∀ x y,
        f (A.step a b * x,B.step u v * y) * (f (x,y))⁻¹ ∈ U := by
  obtain ⟨g,hg,hc',_⟩ := lemma11_3 s hs c hc hm he
  obtain ⟨δ,hd,hh⟩ := central_control hg hc' hu
  obtain ⟨A,B,f,hf,h⟩ := lemma14_1 hq hm hd
  exact ⟨A,B,g ∘ f,hg.comp hf,fun a b ha u v hb x y => hh _ _ (h a b ha u v hb x y)⟩

end Katznelson.CentralShift
end
