module
public import Szemeredi.Dense
public import Szemeredi.SeedModel

/-! # Scope of the recurrence results -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace Szemeredi
universe u v

/-- The remaining joint-law construction is an explicit hypothesis. -/
theorem mixed_of_seeds {k : ℕ} (h : Seeds.Realizable k) (δ : ℝ) (hd : 0 < δ) :
    UniformMixed.{u,v} k δ :=
  mixed_of_idempotent h.idempotent δ hd

theorem corners_of_seeds {k : ℕ} (h : Seeds.Realizable k) (δ : ℝ) (hd : 0 < δ) :
    UniformCorners.{u} k δ :=
  corners_of_mixed (mixed_of_seeds h δ hd)

/-- In every positive length the uniform mixed result holds on an interval
extending strictly below the union bound, including for corner parameters. -/
theorem dense_interval (k : ℕ) (hk : 0 < k) :
    ∃ d : ℝ, 0 < d ∧ d < (k : ℝ) / (k + 1) ∧
      ∀ δ : ℝ, d ≤ δ → UniformMixed.{u,v} k δ ∧ UniformCorners.{u} k δ := by
  let β : ℝ := 1 / (2 * (k+1 : ℝ))
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hb : 0 < β := by unfold β; positivity
  have heq : (k+1 : ℝ) * β = 1/2 := by unfold β; field_simp
  have h1 : 0 < 1 - β - k * β := by linarith
  have hβ' : β ≤ 1 := by nlinarith
  let e := (β^2/2)^2/2
  have he : 0 < e := by unfold e; positivity
  have hK : 0 < (k+1 : ℝ) := by positivity
  have hu : max 0 (((k:ℝ)-k*e)/(k+1)) < k/(k+1 : ℝ) := by
    apply max_lt (by positivity)
    exact (div_lt_div_iff_of_pos_right hK).mpr (sub_lt_self _ (by positivity))
  obtain ⟨d,hd,hd'⟩ := exists_between hu
  refine ⟨d,(max_lt_iff.mp hd).1,hd',?_⟩
  intro δ hδ
  have hm := (div_lt_iff₀ hK).mp ((max_lt_iff.mp hd).2.trans_le hδ)
  have h2 : 0 < δ - k * (1 - δ - (β^2/2)^2/2) := by unfold e at hm; linarith
  exact ⟨mixed_dense hb hβ' h1 h2,corners_of_mixed (mixed_dense hb hβ' h1 h2)⟩

end Szemeredi
