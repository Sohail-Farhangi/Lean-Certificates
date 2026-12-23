module
public import Mixing.StrongMixing
public import Mixing.Koopman
public import Witness.Core
/-! The exact weak limit. We use multiplicative notation for the discrete
group of integers to match the representation theory library. Koopman
pullback has positive time, with no inversion. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter MeasureTheory Mixing
open scoped InnerProductSpace Topology

abbrev ZZ := Multiplicative ℤ
def step : ZZ := Multiplicative.ofAdd 1
def atTime (n : ℕ) : ZZ := Multiplicative.ofAdd n
def times (S : Set ℕ) : Filter ZZ := cofinite ⊓ principal (atTime '' S)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev Rep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  ZZ →* (H ≃ₗᵢ[ℂ] H)

def average (U : Rep H) (x : H) : H :=
  (5/8 : ℂ) • x + (3/16 : ℂ) • (U step x + U step⁻¹ x)

def Equation14 (U : Rep H) (V : H ≃ₗᵢ[ℂ] H) (S : Set ℕ) : Prop :=
  ∀ x y : H, Tendsto (fun n => ⟪x,U n y⟫_ℂ) (times S) (𝓝 ⟪x,V (average U y)⟫_ℂ)

theorem average_lower (U : Rep H) (x : H) :
    ‖x‖ / 4 ≤ ‖average U x‖ := by
  have h₁ : ‖(5/8:ℂ)‖ = 5/8 := by norm_num [norm_div]
  have h₂ : ‖(3/16:ℂ)‖ = 3/16 := by norm_num [norm_div]
  have h := norm_sub_le (average U x) ((3/16:ℂ) • (U step x + U step⁻¹ x))
  have h₃ := norm_add_le (U step x) (U step⁻¹ x)
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h₃
  have he : average U x - (3/16:ℂ) • (U step x + U step⁻¹ x) = (5/8:ℂ) • x :=
    add_sub_cancel_right _ _
  rw [he,norm_smul,norm_smul,h₁,h₂] at h
  linarith

theorem average_injective (U : Rep H) : Function.Injective (average U) := by
  intro x y h
  have e : average U (x-y) = 0 := by
    have a : average U (x-y) = average U x - average U y := by
      simp only [average,map_sub,smul_sub,smul_add]
      abel
    rw [a,h,sub_self]
  have a := average_lower U (x-y)
  rw [e,norm_zero] at a
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
end Witness
