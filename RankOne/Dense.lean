module

public import RankOne.Target
public import RankOne.Cyclic

/-!
# The spectral vectors and their translates are total

Undo the phase in the s-th approximation using cyclic_multiple. The
result approaches any prescribed character times 1 − z as s increases.
One more application of cyclic_multiple suffices, because 1 − z is
nonzero almost everywhere.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

lemma diff_ae : ∀ᵐ x ∂haar, diff x ≠ 0 := by
  have : Nontrivial Circle := by
    refine ⟨1,-1,fun he ↦ ?_⟩
    have hh := congrArg (fun z : Circle ↦ (z:ℂ)) he
    norm_num at hh
  have : Nontrivial T := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).toEquiv.nontrivial
  have h0 : ∀ᵐ x ∂haar, x ≠ (0:T) := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with x hx
  intro he
  apply hx
  apply AddCircle.injective_toCircle (one_ne_zero : (1:ℝ) ≠ 0)
  apply Subtype.ext
  change 1 - coord x = 0 at he
  simpa [coord,char,fourier_one] using (sub_eq_zero.mp he).symm

def differenceVector : K :=
  (diff_cont.memLp_of_hasCompactSupport (.of_compactSpace _)).toLp _

lemma differenceVector_ae : differenceVector =ᵐ[haar] diff := MemLp.coeFn_toLp _

namespace Recipe

variable (R : Recipe)

/-- Remove the phase of the s-th approximation. For large s the
remaining distance from a prescribed multiple of 1-z is small. -/
lemma approximate_difference (A : Submodule ℂ K) (hc : IsClosed (A : Set K))
    (h : ∀ s k, mode k (R.target s) ∈ A) (k : ℤ) (s : ℕ) :
    ∃ v ∈ A, dist (mode k differenceVector) v ≤ 6*rate s := by
  let u : Wave := fun x ↦ char k x / R.gauge s x
  have hu : Measurable u := (char_cont k).measurable.div (R.gauge_meas s)
  have hun : ∀ x, ‖u x‖ = 1 := by
    intro x
    simp only [u,norm_div,char_norm,gauge_norm,div_one]
  let l := mem_unit_mul hu hun (Lp.memLp (R.target s))
  let v : K := l.toLp _
  have hv : v =ᵐ[haar] (fun x ↦ u x * R.target s x) := l.coeFn_toLp
  refine ⟨v,cyclic_multiple A hc (h s) hu hv,le_trans ?_ (R.dist_target s)⟩
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (mode k differenceVector) v,coe_mode k differenceVector,
    differenceVector_ae,hv,Lp.coeFn_sub (R.approx s s) (R.target s),
    R.approx_ae s s] with x e1 e2 e3 e4 e5 e6
  have hg : R.gauge s x ≠ 0 := norm_ne_zero_iff.mp (by rw [gauge_norm]; exact one_ne_zero)
  have hu' : u x * R.gauge s x = char k x := div_mul_cancel₀ _ hg
  rw [e1,Pi.sub_apply,e2,e3,e4,e5,Pi.sub_apply,e6,W_refl,← hu',mul_assoc,← mul_sub,
    norm_mul,hun,one_mul]

theorem target_dense (A : Submodule ℂ K) (hc : IsClosed (A : Set K))
    (h : ∀ s k, mode k (R.target s) ∈ A) : A = ⊤ := by
  have hm : ∀ k, mode k differenceVector ∈ A := by
    intro k
    rw [← SetLike.mem_coe,← hc.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s,hs⟩ := ((rate_zero.const_mul 6).eventually
      (gt_mem_nhds (show (6:ℝ)*0 < ε by simpa))).exists
    obtain ⟨v,hv,hv'⟩ := R.approximate_difference A hc h k s
    exact ⟨v,hv,hv'.trans_lt hs⟩
  apply top_unique
  intro g _
  apply cyclic_multiple A hc hm ((Lp.stronglyMeasurable g).measurable.div diff_cont.measurable)
  filter_upwards [diff_ae,differenceVector_ae] with x hx he
  rw [he,Pi.div_apply,div_mul_cancel₀ _ hx]

end Recipe
end RankOne
