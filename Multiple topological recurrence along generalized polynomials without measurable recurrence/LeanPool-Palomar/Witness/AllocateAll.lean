module
public import Witness.Schedule
public import Witness.Prepare
/-! One selection of periods for every witness. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology
open Tower
variable {X : Type*} [MeasurableSpace X] {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem allocate_all (C : Clock X) (he : Budget ε (η/8)) (ht : ∀ j, Accurate (T j) (ε j))
    {W : Words T ε} {α β : C1} (h : Resonant C.P W α β) :
    ∃ u : ℕ → ℕ, ∃ hu : StrictMono u, Ready (C.select u hu) T ε η ∧
      Nonempty (Score W (C.select u hu).P α β) := by
  choose a ha using fun j => exists_nat_gt (1 / ε j)
  choose b hb using fun j => exists_nat_gt (64 / (min (ε j) (1/128))^4)
  choose c hc using fun j => exists_nat_gt (((T j).len : ℝ) / ε j)
  let demand := fun j (_ : ℕ) => max (c j) (max (a (j+1)) (max (12*(T j).len) (b j)))
  obtain ⟨u,hu,h0,hr',hv⟩ := schedule h C.grows he.positive (a 0) demand
  let D := C.select u hu
  have hr (j) : demand j (D.P j) ≤ D.radix j :=
    (Nat.le_div_iff_mul_le (D.positive j)).mpr (hr' j)
  simp only [demand,max_le_iff] at hr
  have hd (j) : a j ≤ D.P j := by
    cases j with
    | zero => exact h0
    | succ j =>
      rw [← D.factor]
      exact (hr j).2.1.trans (Nat.le_mul_of_pos_left _ (D.positive j))
  have hle (j) : 1 / (D.P j : ℝ) ≤ ε j := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (D.positive j)),mul_comm]
    exact (div_le_iff₀ (he.positive j)).mp ((ha j).le.trans (Nat.cast_le.mpr (hd j)))
  have hpos (j) : 0 < 1 / (D.P j : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (D.positive j))

  have hsum := Summable.of_nonneg_of_le (fun j => (hpos j).le) hle he.sum
  have hp : Placed D T ε (η/8) := by
    refine ⟨he,ht,fun j => ?_⟩
    rw [mul_comm]
    exact (div_lt_iff₀ (he.positive j)).mp
      ((hc j).trans_le (Nat.cast_le.mpr (hr j).1))
  exact ⟨u,hu,⟨⟨hp,hpos,hsum,(hsum.tsum_le_tsum hle he.sum).trans_lt he.total⟩,
    fun j => (hr j).2.2.1,fun j => (hb j).trans_le (Nat.cast_le.mpr (hr j).2.2.2)⟩,
    hv⟩

end Witness.Torus
