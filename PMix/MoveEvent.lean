module

public import PMix.HighTerminal
public import PMix.EventLaw
public import PMix.OffZero

/-! # Arbitrary unions of levels and their Fourier rows -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


theorem move_floor_union {e : ℝ} (he : 0 < e) :
    ∃ ε > 0, ∀ p : ℕ, ∀ E : Set ℝ, E ⊆ Set.Ico 0 1 → MeasurableSet E →
      (P.level p).Names (flag E) → ∀ j : ℕ,
      e < μ.real (failAt (exchange (evenOrder n) x) (flag E) j) →
      ∀ᶠ q : ℕ in atTop, ε < μ.real (failAt (exchange (evenOrder n) x) (flag E) q) := by
  obtain ⟨c,C,hc,hC,hg⟩ := P.event_grid
  obtain ⟨τ,ht,hu⟩ := P.high_terminal hc hC (show 0 < e/8 by positivity)
  obtain ⟨K,hK,hk⟩ := P.clock_transfer (2*D.B)
  let k := Fintype.card (Fin (n+2))
  have hn : 0 < (k:ℝ) := by unfold k; exact_mod_cast Fintype.card_pos
  refine ⟨τ^2*(e/8)/(k*K),by positivity,?_⟩
  intro p E hs hm hf j hj
  have hv := off_zero (rep (evenOrder n) P.norm) j (event E)
  rw [fail_cost _ _ hm] at hv
  obtain ⟨m,h₀⟩ := eventually_atTop.mp (hu p _ (hg p E hs hf) (by linarith only [hj,hv]))

  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (2*total (height A h ω (p+m))))] with q hq
  obtain ⟨N,hN,hlo,hhi⟩ := pick_scale P.regular (p+m) hq
  have h₂ := P.cost_sum ht N hm
  have h₃ := hk N q hlo hhi _ (P.later_names (show p ≤ N by omega) hf)
  rw [div_lt_iff₀ (mul_pos hn hK)]
  refine (mul_lt_mul_of_pos_left (h₀ N (by omega)) (sq_pos_of_pos ht)).trans_le
    (h₂.trans ((sum_le_sum fun J _ ↦ h₃ J).trans_eq ?_))
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold k
  ring

end PMix.Reversal.Chain
