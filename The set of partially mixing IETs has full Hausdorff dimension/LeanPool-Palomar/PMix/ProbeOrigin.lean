module

public import PMix.ProbeFloor

/-! # A diagonal criterion for small displacements throughout a window -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem short_window {v : ℕ → ℕ → ℝ} {s : ℕ → ℝ} {ε : ℝ} (he : 0 < ε)
    (hs : ∀ j, 0 < s j)
    (h : ∀ m k : ℕ → ℕ, Tendsto m atTop atTop →
      Tendsto (fun j ↦ (s (m j))⁻¹*(k j:ℝ)) atTop (𝓝 0) →
      Tendsto (fun j ↦ v (m j) (k j)) atTop (𝓝 0)) :
    ∃ F > 0, ∀ᶠ j in atTop, ∀ i < ⌈F*s j⌉₊, v j i ≤ ε := by
  by_contra hn
  let a : ℕ → ℝ := fun j ↦ 1/((j:ℝ)+1)
  have h₁ (j : ℕ) : ∃ m ≥ j, ∃ k : ℕ, k < ⌈a j*s m⌉₊ ∧ ε < v m k := by
    have ho : 0 < a j := by unfold a; positivity
    have ht : ¬ (∀ᶠ m in atTop, ∀ i < ⌈a j*s m⌉₊, v m i ≤ ε) := fun e ↦ hn ⟨_,ho,e⟩
    obtain ⟨m,hm,hj⟩ := ((not_eventually.mp ht).and_eventually (eventually_ge_atTop j)).exists
    exact ⟨m,hj,by simpa only [not_forall,exists_prop,not_le] using hm⟩
  choose m hm k hk hv using h₁
  have htop : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hl : Tendsto (fun j ↦ (s (m j))⁻¹*(k j:ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto a atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun j ↦ mul_nonneg (inv_pos.mpr (hs _)).le (Nat.cast_nonneg _)) ?_
    intro j
    rw [inv_mul_le_iff₀ (hs _),mul_comm]
    exact (Nat.lt_ceil.mp (hk j)).le
  obtain ⟨j,hj⟩ := ((h m k htop hl).eventually (Iio_mem_nhds he)).exists
  exact (hv j).not_ge (le_of_lt hj)

end PMix.Reversal
