module
public import Covers.TwoTests

/-! Open inequalities for a finite computation at an arbitrary signed time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

abbrev sense (z : D.X) := framed (D.eye z)

theorem sense_cont : Continuous (sense (D:=D)) := by
  have hf : Continuous framed :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  exact hf.comp D.eye_cont

theorem finite_test (j : ℤ) {p : D.X → Pair → Prop}
    (ho : IsOpen {a : D.X × Pair | p a.1 a.2})
    (h : ∀ x, p x (sense ((B.T^j).home x))) :
    ∀ᶠ g in 𝓝 B.T, ∀ x, p x (sense ((g^j).home x)) := by
  have hc : Continuous (fun a : Motion D.X × D.X => ((a.1^j).home a.2)) :=
    eval_cont (continuous_fst.zpow j) continuous_snd
  have hh := ho.preimage (continuous_snd.prodMk (sense_cont.comp hc))
  obtain ⟨V,W,hV,_,hv,hw,hvw⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=B.T)) isCompact_univ hh (by
      rintro ⟨y,x⟩ ⟨hy,_⟩
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact h x)
  exact Filter.mem_of_superset (hV.mem_nhds (hv (Set.mem_singleton _)))
    (fun g hg x => hvw (show (g,x) ∈ V ×ˢ W from ⟨hg,hw (Set.mem_univ x)⟩))

end Katznelson.Eleven.Tempo
end
