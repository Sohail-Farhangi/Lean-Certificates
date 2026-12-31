module

public import PMix.ClockSum
public import PMix.PickScale

/-! # Uniform obstruction to rigidity on moving blocks -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


theorem blocks_move :
    ∃ ε R : ℝ, 0 < ε ∧ 0 < R ∧ ∀ᶠ p : ℕ in atTop,
      ∀ l, P.Fits p l → ∀ I, ∀ q : ℕ, R * total (height A h ω p) ≤ (q:ℝ) →
        ε < μ.real (failAt (exchange (evenOrder n) x) (flag (P.blockSet p I l)) q) := by
  obtain ⟨τ,ht,d,M,hf⟩ := P.block_fault
  obtain ⟨K,hK,hk⟩ := P.clock_transfer (2*D.B)
  have hs := P.positive
  have hd := P.regular.rich.pos
  have hb := D.two
  let k := Fintype.card (Fin (n+2))
  have hn : 0 < (k:ℝ) := by unfold k; exact_mod_cast Fintype.card_pos
  refine ⟨τ^2*(δ*σ/256)/(k*K),2*D.B^M,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop d] with p hp
  intro l hl I q hq
  have h₁ : 2 * total (height A h ω (p+M)) ≤ (q:ℝ) := by
    rw [mul_assoc] at hq
    exact (mul_le_mul_of_nonneg_left (scale_up P.regular p M) (by norm_num)).trans hq
  obtain ⟨N,hN,hlo,hhi⟩ := pick_scale P.regular (p+M) h₁
  have h₂ := P.cost_sum ht N (P.block_meas (P.fits_small hl I))
  have h₃ := hk N q hlo hhi _ (P.later_names (show p ≤ N by omega) (P.block_name (P.fits_small hl I)))

  rw [div_lt_iff₀ (mul_pos hn hK)]
  refine (mul_lt_mul_of_pos_left (hf p l N hp hl hN I) (sq_pos_of_pos ht)).trans_le
    (h₂.trans ((sum_le_sum fun J _ ↦ h₃ J).trans_eq ?_))
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold k
  ring

end PMix.Reversal.Chain
