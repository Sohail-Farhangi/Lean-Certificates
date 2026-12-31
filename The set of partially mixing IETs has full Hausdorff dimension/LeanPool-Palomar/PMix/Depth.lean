module

public import PMix.StableFloor
public import PMix.ChainFactors

/-! # Choosing a bounded number of finer levels for a given scale ratio -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Cuts
open MeasureTheory Filter
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}




theorem clock_below (p : ℕ) (J : Fin (n+2)) :
    δ * total (height A h ω p) ≤ P.clock p J := by
  rw [P.clock_eq]
  exact (P.regular.at_height p).spread J

theorem depth (C : ℝ) :
    ∃ e : ℕ, ∀ p q : ℕ, (q:ℝ) ≤ C * total (height A h ω p) → q ≤ P.clock (p+e) 0 := by
  have hd := P.regular.rich.pos
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (C/δ) (by norm_num : (1:ℝ) < 2)
  refine ⟨e,?_⟩
  intro p q hq
  have hp := P.regular.at_height p
  have hv := height_growth P.regular.rich hp (Window.segment ω p e)
  rw [seg_len,← height_add] at hv
  rw [← Nat.cast_le (α:=ℝ)]
  apply hq.trans
  apply le_trans _ (P.clock_below (p+e) 0)
  apply le_trans _ (mul_le_mul_of_nonneg_left hv hd.le)
  rw [← mul_assoc,mul_comm δ]
  exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mp he).le hp.pos.le

theorem short_blocks (C : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ p q : ℕ, (q:ℝ) ≤ C * total (height A h ω p) →
      ∃ b, Gap (exchange (evenOrder n) x) (base (P.level p).width) b ∧ q ≤ N*b := by
  have hd := P.regular.rich.pos
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (C/δ))
  obtain ⟨hN,hN'⟩ := max_lt_iff.mp hN
  refine ⟨N,Nat.cast_pos.mp hN,?_⟩
  intro p q hq
  obtain ⟨J,_,hJ⟩ := exists_min_image univ (P.clock p) univ_nonempty
  refine ⟨P.clock p J,(P.level p).gap (fun i ↦ hJ i (mem_univ i)),?_⟩
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul]
  refine hq.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (P.clock_below p J) hN.le))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mp hN').le (P.regular.at_height p).pos.le

theorem all_fit (hq : 2 * total (height A h ω p) ≤ (q:ℝ)) (I J : Fin (n+2)) :
    P.clock p I + P.clock p J ≤ q := by
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_add]
  exact (add_le_add (P.clock_high _ I) (P.clock_high _ J)).trans (by rwa [← two_mul])

end PMix.Reversal.Chain
