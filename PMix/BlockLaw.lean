module

public import PMix.BlockFactors
public import PMix.BlockExpansion

/-! # Consecutive blocks have uniform normalized spectral expansions -/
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


def blockLaw (p : ℕ) (I : Fin (n+2)) (l : ℕ) :=
    law (rep (evenOrder n) P.norm) (event (P.blockSet p I l))

instance block_finite (p : ℕ) (I : Fin (n+2)) (l : ℕ) :
    IsFiniteMeasure (P.blockLaw p I l) := by unfold blockLaw; infer_instance

theorem block_grid :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ p l : ℕ, (∀ I, l ≤ P.clock p I) → ∀ I,
      Cascade.GridEstimate (P.blockLaw p I l)
        (height A h ω) p (D.η/2/2) (1/(2*D.B)) c C := by
  have hη := D.rad
  have hb := D.two
  have hd := P.regular.rich.pos
  obtain ⟨K,τ,b,hf⟩ := P.wide_factors (show 0 < D.η/2/2 by positivity)
  have h₁ := (hf 0 0 0).K_pos
  have h₂ := (hf 0 0 0).τ_pos
  have h₃ := (hf 0 0 0).weight
  refine ⟨lossRate K b τ,pulseCost (Fin (n+2)) b τ *
      gridCost (Fin (n+2)) δ⁻¹ (17+(1/(2*D.B))⁻¹),by unfold lossRate; positivity,
      by unfold gridCost pulseCost; positivity,?_⟩
  intro p l hl I
  have hp := pulse_law (ν:=P.blockLaw p I l) (turn_meas _) (turn_time _)
    le_rfl (fun j _ ↦ (P.regular.at_height j).pos) (P.expands_block (hl I)) (hf p l)
  exact hp.grid (β:=1/(2*D.B)) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    linarith) (by unfold pulseCost; positivity)
    (by positivity) (fun s _ ↦ P.total_one s) (law_ae _ _) (P.block_cap hl)

end PMix.Reversal.Chain
