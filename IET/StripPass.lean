module
public import IET.StripSeparation

/-! # Inheritance of a frequency strip by the absolutely continuous part -/

@[expose] public section
open MeasureTheory Filter Set Mixing
open scoped Topology Mixing

namespace IET.Strip

open IET.Boundary

variable {Γ : Type*} [AddCommGroup Γ] [Countable Γ]

/-- A probability distribution on countably many translations whose
Fourier transform vanishes on a prescribed annulus of heights. -/
def Cutoffs (r : Γ →+ ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
  ∃ (m : Measure ℤ) (_ : IsProbabilityMeasure m) (ψ : ℤ → Phase Γ),
    ∀ v, a ≤ |r v| → |r v| ≤ b → (∫ n, wave v (ψ n) ∂m) = 0

theorem pass_strip {ν ξ η : Measure (Phase Γ)}
    [IsFiniteMeasure ξ] [IsFiniteMeasure η] [ν.IsMulLeftInvariant]
    (hac : ξ ≪ ν) (hs : η ⟂ₘ ν)
    {r : Γ →+ ℝ} (hk : Cutoffs r) {H : ℝ} (hH : 0 ≤ H)
    {f : Phase Γ → ℂ} (hf : Integrable f (ξ + η))
    (hstrip : ∀ v, H < |r v| → coefficient (ξ + η) f v = 0) :
    ∀ u, H < |r u| → coefficient ξ f u = 0 := by
  intro u hu
  let _ : Countable (Multiplicative Γ) := Multiplicative.ofAdd.surjective.countable
  obtain ⟨m, hm, ψ, hψ⟩ := hk (|r u| - H) (|r u| + H) (sub_pos.mpr hu) (by linarith)
  apply average hac hs m ψ (fun χ => f χ * wave (-u) χ)
    (integrable_test hf.left_of_add_measure (wave (-u))) (integrable_test hf.right_of_add_measure (wave (-u)))
  intro g
  let v := g.toAdd
  change (∫ n, wave v (ψ n) ∂m) * (∫ χ, f χ * wave (-u) χ * wave v χ ∂(ξ + η)) = 0
  apply mul_eq_zero.mpr
  by_cases h : H < |r (u-v)|
  · right
    refine (integral_congr_ae ?_).trans (hstrip _ h)
    exact .of_forall fun χ => by
      dsimp only
      rw [show -(u-v) = -u + v by abel, wave_add, mul_assoc]
  · left
    have ht := le_of_not_gt h
    apply hψ
    · have he : r (u-v) + r v = r u := by simp
      have hb := abs_add_le (r (u-v)) (r v)
      rw [he] at hb
      linarith
    · calc
        _ = |r u - r (u-v)| := by rw [map_sub, sub_sub_cancel]
        _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl ht)

end IET.Strip
