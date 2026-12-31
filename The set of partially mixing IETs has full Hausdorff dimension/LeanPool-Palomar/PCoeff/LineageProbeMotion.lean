module

public import PCoeff.LineageEventMoves
public import PMix.ProbeEvent
public import PMix.ProbeMove

/-! # Uniform lower bounds for spectral displacement -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}



open PMix.Cuts

theorem event_probe {k : ℕ} {π : Equiv.Perm (Fin k)} {y : Row k} (hy : Normalized y)
    {E : Set ℝ} (hm : MeasurableSet E) {ε : ℝ} (he : 0 < ε) (hl : 0 < l)
    {j : ℕ} (hj : (4*ε)^2 < moves (exchange π y) E j)
    (hs : ∀ a < l, moves (exchange π y) E a ≤ ε^2) :
    ε^2/2 ≤ (law (rep π hy) (event E)).real (Motion.window l j ε) := by
  apply mass_test _ _ he hl
  · rw [event_energy hm]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · by_contra! h
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [fail_cost _ _ hm] at hh
    exact hj.not_ge hh
  intro a ha
  by_contra! h
  have hh := pow_lt_pow_left₀ h he.le (show (2:ℕ) ≠ 0 by decide)
  rw [fail_cost _ _ hm] at hh
  exact hh.not_ge (hs a ha)

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}



open PMix.Cuts

theorem probe_moves {ε : ℝ} (he : 0 < ε) :
    ∃ b > 0, ∀ F G : ℝ, 0 < F → 0 < G → ∃ R > 0, ∀ᶠ p in atTop,
      ∀ E : Set ℝ, E ⊆ Set.Ico 0 1 → MeasurableSet E →
      (P.level p).Names (flag E) → ∀ l j : ℕ,
      F*total (height A h ω p) ≤ l → (j:ℝ) ≤ G*total (height A h ω p) →
      (4*ε)^2 < moves (exchange R₀.π (R₀.strip x)) E j →
      (∀ a < l, moves (exchange R₀.π (R₀.strip x)) E a ≤ ε^2) →
      ∀ q : ℕ, R*total (height A h ω p) ≤ q →
        b < moves (exchange R₀.π (R₀.strip x)) E q := by
  obtain ⟨c,C,hc,hC,hg⟩ := P.event_grid
  obtain ⟨τ,ht,hf⟩ := P.probe_fault he hc hC
  obtain ⟨K,hK,hk⟩ := P.clock_transfer (2*D.B)
  have hb := D.two
  let k := Fintype.card (Fin (n+2))
  have hn : 0 < (k:ℝ) := by unfold k; exact_mod_cast Fintype.card_pos
  refine ⟨τ^2*(ε^2/4)/(k*K),by positivity,?_⟩
  intro F G hF hG
  obtain ⟨d,M,hd⟩ := hf F G hF hG
  refine ⟨2*D.B^M,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop d] with p hp
  intro E hs hm hn' l j hl hj hv hu q hq
  have hl' : 0 < l := Nat.cast_pos.mp ((mul_pos hF (P.regular.at_height p).pos).trans_le hl)
  have h₁ : 2 * total (height A h ω (p+M)) ≤ (q:ℝ) := by
    rw [mul_assoc] at hq
    exact (mul_le_mul_of_nonneg_left (scale_up P.regular p M) (by norm_num)).trans hq
  obtain ⟨N,hN,hlo,hhi⟩ := pick_scale P.regular (p+M) h₁
  have h₂ := P.cost_sum ht N hm
  have h₃ := hk N q hlo hhi _ (P.later_names (show p ≤ N by omega) hn')
  have hf' := hd p N hp hN _ _ hl hj _ (hg p E hs hn')
    (event_probe (R₀.norm P.norm) hm he hl' hv hu)
  rw [div_lt_iff₀ (mul_pos hn hK)]
  refine (mul_lt_mul_of_pos_left hf' (sq_pos_of_pos ht)).trans_le
    (h₂.trans ((sum_le_sum fun J _ ↦ h₃ J).trans_eq ?_))
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold k moves
  ring

end PMix.Lineage.Chain
end
