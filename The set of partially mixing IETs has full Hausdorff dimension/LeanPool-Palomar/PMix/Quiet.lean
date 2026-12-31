module

public import PMix.SingleSlice

/-! # Uniform one-frequency bounds from the suffix cascade -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tower MeasureTheory Filter Real Finset
open scoped Classical Topology
namespace PMix.Cascade

variable {k : ℕ} {H : ℕ → Row k} {η ρ c C β : ℝ} {S : Set ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p N L : ℕ}


def quiet (H : ℕ → Row k) (η ρ : ℝ) (S : Set ℝ) (N L : ℕ) :=
    {x | x ∈ S ∧ weight (fault H (η/2) x) (N-L) N < ρ * L / 2}

theorem Pinched.quiet_bound (hp : Pinched H η ρ β) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 ≤ C) (hr : 0 < ρ) :
    ∀ᶠ L : ℕ in atTop, ∀ p N : ℕ, p+L ≤ N → ∀ ν : Measure ℝ, ∀ [IsFiniteMeasure ν],
      GridEstimate ν H p (η/2/2) β c C → ∀ S : Set ℝ,
      (∀ t ∈ S, ρ*↑(N-p) ≤ weight (fault H (η/2) t) p N) →
      ν.real (quiet H η ρ S N L) ≤ exp (-(c*ρ/4))^L / (1-exp (-(c*ρ/4))) * C := by
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (hp.uniform c C)
  obtain ⟨q,hq⟩ := exists_nat_gt (1/ρ)
  filter_upwards [eventually_ge_atTop m₀,eventually_ge_atTop q] with L hl hL
  have hρ : 1 ≤ ρ * L := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hr).mp (hq.trans_le (Nat.cast_le.mpr hL))).le

  intro p N hN ν _ g S hn
  apply union_bound (F:=fun m ↦ {x | Slice H η ρ N m x 0}) (M:=N-p+1)
    hC (exp_pos _).le (exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity)))
  · intro z hz
    obtain ⟨m,hm,hp',he⟩ := single_crossing hη hr hρ (show L ≤ N-p by omega) hz.2 (hn _ hz.1)
    exact ⟨m,Finset.mem_Ico.mpr ⟨hm.le,by omega⟩,he⟩
  intro m hm
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hm
  refine (hm₀ m (hl.trans h₁) p ν g N (by omega)).trans_eq ?_
  rw [mul_comm (-(c*ρ/4)),exp_nat_mul]

end PMix.Cascade
