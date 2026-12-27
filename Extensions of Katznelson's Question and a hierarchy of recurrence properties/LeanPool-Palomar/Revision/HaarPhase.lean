module
public import Revision.TwoSpeeds

/-! Lemma 19.1. Integrate the finite grid on each orbit; no oscillatory integral is needed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


theorem lemma19_1 (L : Finset C(Spin,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ a : Spin → Spin, Continuous a ∧ ∀ F ∈ L, ∀ w z : Spin,
      |(∫ t in Set.Ioc (0:ℝ) 1, F (w * a (rot (t:Torus) * z))) - ∫ y, F y ∂law| < ε := by
  obtain ⟨m,a,s,hm,ha,_,hs,h⟩ := two_speeds L (half_pos he)
  refine ⟨a,ha,fun F hF w z => ?_⟩
  let f (t : Torus) : ℝ := F (w * a (rot t * z))
  have hc : Continuous f :=
    F.continuous.comp (continuous_const.mul (ha.comp (rot_cont.mul continuous_const)))
  let g (i : Fin m) (x : Torus) := f (s z i + x)
  have hg (i : Fin m) : Continuous (g i) := hc.comp (continuous_const.add continuous_id)
  let H (x : Torus) := mean fun i => g i x
  have hH : Continuous H := continuous_finsetSum _ fun i _ => continuous_const.mul (hg i)
  have hn (x : Torus) : |H x - ∫ y, F y ∂law| ≤ ε/2 := by
    have ht := h F hF (rot x * z) w
    simpa only [H,g,f,rot_add,mul_assoc,hs] using ht
  have ht := integral_bound (μ:=AddCircle.haarAddCircle) hn
    (hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hI : (∫ x, H x ∂AddCircle.haarAddCircle) =
      ∫ t in Set.Ioc (0:ℝ) 1, f (t:Torus) := by
    unfold H
    rw [integral_mean g (fun i => (hg i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    simp only [g,integral_add_left_eq_self,mean_const hm]
    have hb := AddCircle.integral_preimage 1 0 f
    rw [zero_add,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] at hb
    exact hb.symm
  rw [hI] at ht
  exact ht.trans_lt (half_lt_self he)

end Katznelson.Sampler
end
