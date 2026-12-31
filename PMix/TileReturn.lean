module

public import PMix.Tiles

/-! # One sequence works for all measurable sets -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PMix

variable {T : ℝ → ℝ} {c : ℝ} {a r : ℕ → ℝ} {q : ℕ → ℕ}

def UniformReturn (T : ℝ → ℝ) (q : ℕ → ℕ) (c : ℝ) :=
  ∀ A : Set ℝ, MeasurableSet A →
    c * μ.real A ≤ liminf (fun j ↦ corr T A A (q j)) atTop

theorem return_of_tiles (ht : MeasurePreserving T μ μ)
    (hc : 0 < c) (ha : Tendsto a atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ j, Nonempty (Tiles (nearSet T (q j) (r j)) c (a j))) :
    UniformReturn T q c := by
  intro A hA
  have hl : c * μ.real A ≤ liminf (nearMass T q r A) atTop :=
    tiles_lower hc (fun j ↦ nearSet_measurable ht.measurable _ _) ha h hA
  have h₀ : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ corr T A A (q j)) :=
    isBoundedUnder_of_eventually_ge (a := (0:ℝ)) (Eventually.of_forall fun _ ↦ corr_nonneg ..)
  have h₁ : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ corr T A A (q j)) :=
    isBoundedUnder_of_eventually_le (a := μ.real A) (Eventually.of_forall fun _ ↦ corr_le ..)
  rw [le_liminf_iff h₁.isCoboundedUnder_ge h₀]
  intro b hb
  obtain ⟨u,hu,hu'⟩ := exists_between hb
  filter_upwards [eventually_lt_of_lt_liminf (hu'.trans_le hl) (nearMass_below T q r A),
    nearMass_le_corr ht q hr hA (sub_pos.mpr hu)] with j hj hj'
  linarith only [hj,hj']

end PMix
