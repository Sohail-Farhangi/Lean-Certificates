module
public import Revision.UMAb

/-! The motion of a smooth central configuration converges pointwise. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
open Curves NormedSpace
variable {A : Register} {K E : Type} [Group K] [MetricSpace K] [NormedRing E]
    [NormedAlgebra ℝ E] [CompleteSpace E] [CompactSpace K] [IsTopologicalGroup K]
    (P : Pack A K) (ρ : Model K E)
variable [FiniteDimensional ℝ E]

variable [ProperSpace E]

theorem follows {v : A.Row → E} (hv : v ∈ ρ.lie (L P) (closed_L P))
    (hc : ∀ r k, Commute (v r) (ρ.rep k)) (hs : Smooth (A:=A) v)
    {x : Array A K} (he : ∀ r, ρ.rep (x r) = exp (v r)) :
    Tendsto (fun t => twist A t x) around (𝓝 x) := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  have hh (r : A.Row) : v r ∈ ρ.ab.tangent := by
    apply ρ.ab_tangent _ (hc r)
    intro t
    obtain ⟨y,_,hy⟩ := ρ.section_exp _ _ hv t
    exact ⟨_,hy r⟩
  apply tendsto_pi_nhds.mpr
  intro r
  let f := fun t => v (A.move t r) - v r
  have hm (t : ℤ) : f t ∈ ρ.ab.tangent := ρ.ab.tangent.sub_mem (hh _) (hh _)
  have ht := (ρ.ab.limit ρ.abelian ρ.recurrent f hm (hs r)).mul
    (tendsto_const_nhds (x:=exp (v r)))
  rw [one_mul] at ht
  rw [(ρ.cont.isClosedEmbedding ρ.faith).isEmbedding.tendsto_nhds_iff,he]
  apply ht.congr'
  filter_upwards with t
  change exp (f t) * exp (v r) = ρ.rep (x (A.move t r))
  rw [← exp_add_of_commute (ρ.ab.comm ρ.abelian (hm t) (hh r)),he]
  simp [f]


end Stability

end RegisterAction

end Katznelson.Lifting
end
