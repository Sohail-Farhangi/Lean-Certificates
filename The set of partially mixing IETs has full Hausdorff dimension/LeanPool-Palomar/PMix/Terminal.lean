module

public import PMix.PairVolume
public import Mathlib.Algebra.Ring.GeomSum

/-! # Exponential terminal bound: summation over all possible first crossings -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window MeasureTheory Filter Real
open scoped Classical Topology
namespace PMix.Cascade

variable {k : ℕ} {H : ℕ → Row k} {η ρ c C β : ℝ} {S : Set ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p : ℕ}

def terminal (H : ℕ → Row k) (η ρ : ℝ) (S : Set ℝ) (N L : ℕ) :=
    {z : ℝ × ℝ | z.1-z.2 ∈ S ∧
      weight (fault H (η/2) (z.1-z.2)) (N-L) N < ρ * L / 2}

theorem union_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Set X} {F : ℕ → Set X} {L M : ℕ} {D q : ℝ} (hd : 0 ≤ D)
    (hq : 0 ≤ q) (hq' : q < 1)
    (hsub : ∀ z ∈ E, ∃ m ∈ Finset.Ico L M, z ∈ F m)
    (hb : ∀ m ∈ Finset.Ico L M, μ.real (F m) ≤ q^m * D) :
    μ.real E ≤ q^L / (1-q) * D := by
  have h : E ⊆ ⋃ m ∈ Finset.Ico L M, F m :=
    fun z hz ↦ by
      obtain ⟨m,hm,he⟩ := hsub z hz
      exact Set.mem_iUnion₂.mpr ⟨m,hm,he⟩
  refine (measureReal_mono (μ:=μ) h (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hb).trans ?_))
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hd
  apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
  rcases le_total L M with h|h
  · rw [geom_sum_Ico_mul_neg q h]
    exact sub_le_self _ (pow_nonneg hq _)
  rw [Finset.Ico_eq_empty_of_le h,Finset.sum_empty,zero_mul]
  exact pow_nonneg hq _

theorem GridEstimate.terminal (g : GridEstimate ν H p (η/2/2) β c C)
    (hc : 0 < c) (hC : 0 ≤ C) (hr : 0 < ρ)
    (hp : Pinched H η ρ β) (hi : Initial H η ρ p S) :
    ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (ν.prod ν).real (Cascade.terminal H η ρ S N L) ≤
        exp (-(c*ρ/4))^L / (1-exp (-(c*ρ/4))) * (2 * (C * ν.real Set.univ)) := by
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (g.slices hp)
  obtain ⟨q,hq⟩ := exists_nat_gt (1/ρ)
  filter_upwards [eventually_ge_atTop m₀,eventually_ge_atTop q] with L hl hL
  have hρ : 1 ≤ ρ * L := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hr).mp (hq.trans_le (Nat.cast_le.mpr hL))).le
  filter_upwards [hi,eventually_ge_atTop (p+L)] with N hn hN
  apply union_bound (F:=paired H η ρ N) (M:=N-p+1)
    (by positivity) (exp_pos _).le (exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity)))
  · intro z hz
    obtain ⟨m,hm,hp',he⟩ := pair_crossing hr hρ (show L ≤ N-p by omega) hz.2 (hn _ hz.1)
    exact ⟨m,Finset.mem_Ico.mpr ⟨hm.le,by omega⟩,he⟩
  intro m hm
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hm
  refine (pair_bound (hm₀ m (hl.trans h₁) N (by omega))).trans_eq ?_
  rw [mul_comm (-(c*ρ/4)),exp_nat_mul]
  ring

end PMix.Cascade
