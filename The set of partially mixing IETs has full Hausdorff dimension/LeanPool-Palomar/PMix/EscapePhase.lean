module

public import PMix.AllWindows
public import PMix.TowerPhase

/-! # Initial frequencies cannot return to zero along every tower height -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree PMix.Tower Filter Topology Finset
open scoped Classical
namespace PMix.Window
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A} {t : ℝ}

theorem away_of_small_phase {x : Row k} {η : ℝ} (he : 0 < η)
    (ha : away η x) (hp : ∀ i, dist (phase (x i)) 1 < η) : False := by
  let z : Fin k → ℤ := fun i ↦ round (x i)
  apply (ha (integerRow z) ⟨z,rfl⟩).not_ge
  rw [norm_sub_rev]
  refine (pi_norm_le_iff_of_nonneg he.le).mpr fun i ↦ ?_
  have hu := phase_gap (x i) 0
  rw [sub_zero,phase_zero,← dist_eq_norm] at hu
  rw [Pi.sub_apply,Real.norm_eq_abs]
  change Rounding.error (x i) ≤ η
  linarith only [hu,hp i,he]

theorem Regular.escape (r : Regular D δ h ω) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ¬ ∀ i, Tendsto (fun b ↦ phase (t * height A h ω b i)) atTop (𝓝 1) := by
  intro hf
  have hu : ∀ᶠ b in atTop, ∀ i, dist (phase (t * height A h ω b i)) 1 < D.η :=
    eventually_all.mpr fun i ↦ Metric.tendsto_nhds.mp (hf i) _ D.rad
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  have he := lt_min ht.1 (sub_pos.mpr ht.2)
  obtain ⟨n,hn,hn'⟩ := ((r.initial_compact he).and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop D.frac).eventually
      (eventually_ge_atTop (N:ℝ)))).exists
  have hh := hn t ⟨min_le_left _ _,by linarith [min_le_right t (1-t)]⟩
  have hi : hits (height A h ω) D.η t 0 n ⊆ range N := by
    intro b hb
    apply mem_range.mpr
    by_contra! hb'
    have hw := (mem_filter.mp hb).2
    rw [zero_add] at hw
    exact away_of_small_phase D.rad hw (hN b hb')
  have hl := card_le_card hi
  rw [card_range] at hl
  exact hh.not_ge ((Nat.cast_le.mpr hl).trans hn')

end PMix.Window
