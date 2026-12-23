module
public import Witness.Frequency
public import Witness.Equation
/-! All finite requests leave arbitrary additional growth available. -/
@[expose] public section
noncomputable section
namespace Witness.Tower
open Random Filter
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

structure Ready (C : Clock X) (T : ℕ → Tile) (ε : ℕ → ℝ) (η : ℝ) :
    Prop extends SpaceRoom C T ε η where
  copies : ∀ j, 12 * (T j).len ≤ C.radix j
  draws : ∀ j, (64 : ℝ) / (min (ε j) (1/128))^4 < C.radix j

theorem Ready.tall (h : Ready C T ε η) (j : ℕ) : 12 ≤ C.radix j :=
  (Nat.le_mul_of_pos_right 12 (show 0 < (T j).len from lt_of_lt_of_le
    (by decide) (T j).bound)).trans (h.copies j)

theorem Ready.realize (h : Ready C T ε η) :
    ∃ B : Plan C, Irregular B T ε ∧ B.Balanced T ∧
      Equation14 (B.system T).koopmanRep (B.V T) (along T C.P) := by
  have hp (j) := lt_min (h.places.budget.positive j) (show (0:ℝ)<1/128 by norm_num)
  choose E he using fun j =>
    sampling (hp j) (min_le_right _ _) (h.tall j) (h.draws j) (T j)
  let B := Plan.cuts C E
  have ht : Irregular B T ε := he
  have hb := ht.balanced h.toSpaceRoom
  exact ⟨B,ht,hb,hb.limit h.toSpaceRoom⟩

theorem allocate (C : Clock X) (he : Budget ε (η/8)) (ht : ∀ j, Accurate (T j) (ε j))
    (init : ℕ) (demand : ℕ → ℕ → ℕ) :
    ∃ u : ℕ → ℕ, ∃ hu : StrictMono u, Ready (C.select u hu) T ε η ∧
      init ≤ C.P (u 0) ∧ ∀ j, demand j (C.P (u j)) ≤ (C.select u hu).radix j := by
  choose a ha using fun j => exists_nat_gt (1 / ε j)
  choose b hb using fun j => exists_nat_gt (64 / (min (ε j) (1/128))^4)
  obtain ⟨u,hu,hp,h0,hr⟩ := C.placement he ht (max init (a 0))
    (fun j p => max (demand j p) (max (a (j+1)) (max (12*(T j).len) (b j))))
  let D := C.select u hu
  simp only [max_le_iff] at h0 hr
  have hd (j) : a j ≤ D.P j := by
    cases j with
    | zero => exact h0.2
    | succ j =>
      rw [← D.factor]
      exact (hr j).2.1.trans (Nat.le_mul_of_pos_left _ (D.positive j))
  have hle (j) : 1 / (D.P j : ℝ) ≤ ε j := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (D.positive j)),mul_comm]
    exact (div_le_iff₀ (he.positive j)).mp ((ha j).le.trans (Nat.cast_le.mpr (hd j)))
  have hpos (j) : 0 < 1 / (D.P j : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (D.positive j))

  have hsum := Summable.of_nonneg_of_le (fun j => (hpos j).le) hle he.sum
  exact ⟨u,hu,⟨⟨hp,hpos,hsum,(hsum.tsum_le_tsum hle he.sum).trans_lt he.total⟩,
    fun j => (hr j).2.2.1,fun j => (hb j).trans_le (Nat.cast_le.mpr (hr j).2.2.2)⟩,
    h0.1,fun j => (hr j).1⟩
end Witness.Tower
