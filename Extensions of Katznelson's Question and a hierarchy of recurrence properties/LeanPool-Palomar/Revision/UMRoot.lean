module
public import Revision.UMPower
public import Revision.UMFollows

/-! Extracting central roots compatible with the register action. -/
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
omit [ProperSpace E] [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem smul_smooth {v : A.Row → E} (h : Smooth (A:=A) v) (c : ℝ) :
    Smooth (A:=A) (c • v) := by
  intro r φ
  simp only [Pi.smul_apply,← smul_sub,map_smul,smul_eq_mul]
  exact (h r φ).scale c

theorem central_root {v : A.Row → E} (hv : v ∈ ρ.lie (L P) (closed_L P))
    {x : Array A K} (he : ∀ r, ρ.rep (x r) = exp (v r)) (m : ℕ) (hm : 0 < m) :
    ∃ y ∈ L P, Centers (A:=A) y ∧ Rel P x (y^m) ∧
      Tendsto (fun t => twist A t y) around (𝓝 y) := by
  let +nondep : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  obtain ⟨w,hw,hs,hl,hc⟩ := central_lift P ρ hv
  obtain ⟨y,hy,he'⟩ := ρ.section_exp _ _ hl (m:ℝ)⁻¹
  have hy' (r : A.Row) : ρ.rep ((y^m) r) = exp (w r) := by
    rw [Pi.pow_apply,map_pow,he',← exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),one_smul]
  refine ⟨y,hy,?_,?_,?_⟩
  · intro z
    show y*z = z*y
    ext1 r
    apply ρ.faith
    rw [Pi.mul_apply,Pi.mul_apply,map_mul,map_mul,he']
    exact ((hc r _).smul_left _).exp_left

  · apply Rel.symm
    obtain ⟨z,hz,hz'⟩ := ρ.section_exp P.H P.closed hw 1
    have hz'' : y^m*x⁻¹ = z := by
      ext1 r
      have hr : Commute (w r) (v r) := by
        apply comm_diff
        intro t
        obtain ⟨a,_,ha⟩ := ρ.section_exp _ _ hv t
        rw [← ha]; exact hc r _
      apply ρ.faith
      rw [Pi.mul_apply,Pi.inv_apply,map_mul,hy',ρ.neg_curve (he r),hz',one_smul,Pi.sub_apply,
        sub_eq_add_neg,exp_add_of_commute hr.neg_right]
    unfold Rel
    rwa [hz'']
  · exact follows P ρ ((ρ.lie (L P) (closed_L P)).smul_mem (m:ℝ)⁻¹ hl)
      (fun r k => (hc r k).smul_left _) (smul_smooth hs _) he'

end Stability

end RegisterAction

end Katznelson.Lifting
end
