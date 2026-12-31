module

public import PMix.BlockEvent

/-! # Consecutive blocks have uniform phase loss and cap -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


theorem wide_factors {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∃ τ b : ℝ, ∀ p l : ℕ, ∀ t : ℝ, Tower.Factors (P.parts.wide p l t)
      (Cascade.fault (height A h ω) ε t) p K t τ b := by
  obtain ⟨d,hc⟩ := P.common
  have hb := D.two
  have hd := P.regular.rich.pos
  refine ⟨d+2,ε / D.B ^ d,δ / D.B ^ (d+2),?_⟩
  intro p l t
  apply P.parts.factors_wide
  refine ⟨by omega,by positivity,by positivity,?_⟩
  intro s hs q hq J
  exact ⟨_,P.parts.row_factor hs hq t J,fun h hf ↦ P.strict hc he hq h hf J⟩

theorem block_cap (hl : ∀ I, l ≤ P.clock p I) (q : ℕ) (hq : p ≤ q) :
    Sampling.Capped (fun t ↦ P.parts.wide p l t q) (total (height A h ω q)) δ⁻¹ := by
  have hu := P.regular.at_height q
  refine P.parts.wide_cap hq hl hu.pos P.regular.rich.pos ?_ (P.clock_high q)
  intro J
  change _ ≤ (P.clock q J:ℝ)
  rw [P.clock_eq]
  exact hu.spread J

end PMix.Reversal.Chain
