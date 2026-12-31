module

public import PMix.Displaced

/-! # From a lattice fault to a strict loss in every row -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Tower
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


set_option maxHeartbeats 600000 in
theorem strict {ε t : ℝ} {d : ℕ} (hc : P.parts.Common d 0) (he : 0 < ε)
    {p q : ℕ} (hpq : p ≤ q) (h₀ : q = p+(d+2)) (hf : Cascade.fault (height A h ω) ε t p)
    (J : Fin (n+2)) :
    ((P.parts.tile hpq J).stack (P.parts.pos q J)).Separated t (ε / D.B ^ d) (δ / D.B ^ (d+2)) := by
  subst q
  obtain ⟨I,hi⟩ := P.displaced he hf d
  obtain ⟨u,hu,hv⟩ := P.parts.repeated P.full hc p I J
  rw [Nat.add_assoc] at hu hv
  refine P.parts.split_stack hpq hu hv (by have := P.parts.pos (p+d) I; omega)
    (P.weight_lower p (d+2) 0 J) ?_
  rw [Nat.cast_add,add_sub_cancel_left]
  exact hi.le

theorem factors {ε : ℝ} (he : 0 < ε) (p : ℕ) :
    ∃ K : ℕ, ∃ τ b : ℝ, ∀ t : ℝ, Factors (P.parts.rows p t)
      (Cascade.fault (height A h ω) ε t) p K t τ b := by
  obtain ⟨d,hc⟩ := P.common
  have hb := D.two
  have hd := P.regular.rich.pos
  refine ⟨d+2,ε / D.B ^ d,δ / D.B ^ (d+2),?_⟩
  intro t
  refine ⟨by omega,by positivity,by positivity,?_⟩
  intro s hs q hq J
  exact ⟨_,P.parts.row_factor hs hq t J,fun h hf ↦ P.strict hc he hq h hf J⟩

theorem row_cap (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q ≥ p, Sampling.Capped (fun t ↦ P.parts.rows p t q)
      (total (height A h ω q)) K := by
  have hd := P.regular.rich.pos
  have ht := (P.regular.at_height p).pos
  refine ⟨total (height A h ω p)/δ,by positivity,?_⟩
  intro q _
  apply P.parts.capped (P.clock_high q)
  intro J I
  have hs := P.regular.at_height q
  have hm := hs.spread J
  change (P.clock p I:ℝ) / P.clock q J ≤ _
  rw [P.clock_eq q]
  have hpos := hs.pos
  conv_rhs => rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc,← mul_inv,← div_eq_mul_inv]
  exact div_le_div₀ ht.le (P.clock_high p I) (mul_pos hd hpos) hm

end PMix.Reversal.Chain
