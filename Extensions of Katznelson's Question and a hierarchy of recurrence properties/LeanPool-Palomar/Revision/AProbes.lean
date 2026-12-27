module
public import Revision.AAction

/-! Test uniform rigidity with bounded scalar functions on a factor. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

variable {P : Plane} {V : Times}

theorem gap {u : P.X → ℝ} {x : P.H} (h : x =ᵐ[P.μ] u) (a : Pair) :
    dist (P.U a x) x ^ 2 = ∫ z, (u (P.S a z) - u z)^2 ∂P.μ :=
  formula ((P.u_ae a x).trans (h.comp_tendsto (P.mp a).quasiMeasurePreserving.tendsto_ae)) h

def Follows (V : Times) (P : Plane) (u : P.X → ℝ) :=
  ∀ n : ℕ → ℤ, (∀ i, n i ∈ V i) → ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
    ∃ ψ : ℕ → ℕ, ∀ᵐ z ∂P.μ, Tendsto (fun i => u (P.S (b (n (φ (ψ i)))) z)) atTop (𝓝 (u z))

theorem observed (hr : Resolves V P) {u : P.X → ℝ}
    (hm : Measurable u) (hb : ∀ z, ‖u z‖ ≤ 1) (hu : Follows V P u) :
    u ∘ P.S (b 1) =ᵐ[P.μ] u := by
  have hl : MemLp u 2 P.μ := MemLp.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)
  let x : P.H := hl.toLp u
  have hh : x =ᵐ[P.μ] u := hl.coeFn_toLp
  have hx : Quiet V P x := by
    intro n hn
    apply tendsto_of_subseq_tendsto
    intro φ hφ
    obtain ⟨ψ,hψ⟩ := hu n hn φ hφ
    refine ⟨ψ,?_⟩
    let a := fun i => b (n (φ (ψ i)))
    have ht : Tendsto (fun i => dist (P.U (a i) x) x ^ 2) atTop (𝓝 0) := by
      simp_rw [gap hh]
      rw [← integral_zero P.X ℝ (μ:=P.μ)]
      apply tendsto_integral_of_dominated_convergence (fun _ => 4)
      · exact fun i => (((hm.comp (P.mp _).measurable).sub hm).pow_const 2).aestronglyMeasurable
      · exact integrable_const _
      · intro i
        filter_upwards with z
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          ((add_le_add (hb _) (hb _)).trans (by norm_num : (1:ℝ)+1 ≤ 2))) 2 |>.trans (by norm_num)
      filter_upwards [hψ] with z hz
      simpa using (hz.sub (tendsto_const_nhds (x:=u z))).pow 2
    exact tendsto_iff_dist_tendsto_zero.mpr (by
      simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using ht.sqrt)
  have he := P.u_ae (b 1) x
  rw [hr x hx] at he
  exact ((he.trans (hh.comp_tendsto (P.mp _).quasiMeasurePreserving.tendsto_ae))).symm.trans hh

end Katznelson.Lifting.Averaging
end
