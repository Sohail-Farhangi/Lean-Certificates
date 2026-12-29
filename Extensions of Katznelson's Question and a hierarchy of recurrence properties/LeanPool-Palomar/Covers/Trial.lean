module
public import Covers.Gauge
public import Covers.Wave
public import Revision.TBalance
public import Revision.TIntegrate

/-! The short-motion condition is open and is attained at a gauge. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack.Clock
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain

variable {n : ℕ}

open ShortCover

variable (i : Fin n) (M : Margin) (W : Wave M)

theorem close (b : ℕ) (g : Motion (X n))
    (h : ∀ x, dist (obs i M W (g.home x)) (R^b * obs i M W x) < M.δ) :
    ∀ᶠ v in 𝓝 g, ∀ x, dist (obs i M W (v.home x)) (R^b * obs i M W x) < M.δ := by
  have hc : Continuous (fun p : Motion (X n) × X n =>
      dist (obs i M W (p.1.home p.2)) (R^b * obs i M W p.2)) :=
    ((obs_cont i M W).comp (eval_cont continuous_fst continuous_snd)).dist
      (continuous_const.mul ((obs_cont i M W).comp continuous_snd))
  exact tube hc h

theorem to_pow (g : Motion (X n)) (b : ℕ) (x : X n) :
    g.home^[b] x = (g^b).home x := by
  rw [← Paper.at_nat]
  exact run_nat g b x

theorem trial_point :
    ∃ ψ : Motion (X n), Tri ψ 0 ∧ ∀ᶠ c in 𝓝 (chart ψ), Short c.1.home (obs i M W) M.δ := by
  obtain ⟨ψ,hψ,h⟩ := stage i (mark W.p 1)
  refine ⟨ψ,hψ, eventually_all.mpr (fun b => ?_)⟩
  have ht (x : X n) :
      dist (obs i M W ((((chart ψ).1)^b.val).home x))
        (R^b.val * obs i M W x) < M.δ := by
    simp only [obs,h,Pi.mul_apply,Pi.pow_apply,marks,pow_one]
    exact wave M W b.val (by omega) _
  have he := ((continuous_fst.pow b.val).tendsto (chart ψ)).eventually
    (close i M W b.val _ ht)
  exact he.mono (fun y hy x => by rw [to_pow]; exact hy x)

end Katznelson.Stack.Clock
end
