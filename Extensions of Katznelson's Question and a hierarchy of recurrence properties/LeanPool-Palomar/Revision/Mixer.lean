module
public import Revision.Double

/-! Uniformly compress a rotating pair by Appendix A. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


open UnitVector

theorem mixer {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℕ, 2 ≤ b ∧ ∃ δ > 0, ∀ f : Torus → Spin, Continuous f →
      ∃ P : Spin → Spin, Continuous P ∧
        ∀ a : Torus, (∀ u, dist (f (a+u)) (rot (root b) * f u) < δ) →
        ∀ x, dist (P (rot a*x)) (rot (root q)*P x) < ε := by
  obtain ⟨b,hb,⟨r,_,hpow⟩,g,hg,ht⟩ := cyclic_sphere (d:=4) (by decide) hq
  have hb' : 0 < b := by rw [hpow]; exact pow_pos (by omega) _
  let h (p : Time × Spin × Spin) := g (pair p.1 p.2.1 p.2.2)
  obtain ⟨δ,hd,hnear⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (hg.comp pair_cont)) ε he
  refine ⟨b,hq.trans (Nat.le_of_dvd hb' hb),δ,hd,fun f hf => ?_⟩
  let P (x : Params) := h (x.1,f x.2.1,f x.2.2)
  have hp : Continuous P := (hg.comp pair_cont).comp
    (continuous_fst.prodMk ((hf.comp continuous_snd.fst).prodMk (hf.comp continuous_snd.snd)))
  have hs (x y : Params) (hx : flatten x = flatten y) : P x = P y := by
    obtain ⟨he,hu,hv⟩ := flatten_fiber x y hx
    change g (pair x.1 (f x.2.1) (f x.2.2)) = g (pair y.1 (f y.2.1) (f y.2.2))
    rw [← he]
    by_cases hn : x.1 = 0
    · rw [hn,hu (by rw [hn]; exact zero_ne_one)]
      exact congrArg g (pair_zero _ _ _)
    by_cases hm : x.1 = 1
    · rw [hm,hv hn]
      exact congrArg g (pair_one _ _ _)
    rw [hu hm,hv hn]
  obtain ⟨p,hp',heq⟩ := compact_descent flatten_cont flatten_onto hp hs
  refine ⟨p,hp',fun a ha x => ?_⟩
  obtain ⟨y,rfl⟩ := flatten_onto x
  rw [← flatten_shift,heq,heq]
  change dist (g (pair y.1 (f (a+y.2.1)) (f (a+y.2.2))))
    (rot (root q)*g (pair y.1 (f y.2.1) (f y.2.2))) < _
  rw [← ht,← pair_equiv]
  apply hnear (a := (y.1,f (a+y.2.1),f (a+y.2.2)))
    (b := (y.1,rot (root b)*f y.2.1,rot (root b)*f y.2.2))
  rw [Prod.dist_eq,Prod.dist_eq,dist_self]
  exact max_lt hd (max_lt (ha _) (ha _))

end Katznelson.Sampler
end
