module

public import PMix.EventRows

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


theorem event_grid :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ p : ℕ, ∀ E : Set ℝ, E ⊆ Set.Ico 0 1 →
      (P.level p).Names (flag E) →
      GridEstimate (law (rep (evenOrder n) P.norm) (event E))
        (height A h ω) p (D.η/2/2) (1/(2*D.B)) c C := by
  have hη := D.rad
  have hb := D.two
  have hd := P.regular.rich.pos
  obtain ⟨K,τ,b,hf⟩ := P.event_factors (show 0 < D.η/2/2 by positivity)
  have hw : (P.level 0).Names (flag ∅) := by
    intro I u hu y hy z hz
    simp [flag]
  have h₁ := (hf 0 ∅ hw 0).K_pos
  have h₂ := (hf 0 ∅ hw 0).τ_pos
  have h₃ := (hf 0 ∅ hw 0).weight
  refine ⟨lossRate K b τ,pulseCost (Fin (n+2)) b τ *
      gridCost (Fin (n+2)) δ⁻¹ (17+(1/(2*D.B))⁻¹),by unfold lossRate; positivity,
      by unfold gridCost pulseCost; positivity,?_⟩
  intro p E hs he
  have hp := pulse_law (ν:=law (rep (evenOrder n) P.norm) (event E)) (turn_meas _) (turn_time _)
    le_rfl (fun j _ ↦ (P.regular.at_height j).pos) (P.expands_event hs he) (hf p E he)
  exact hp.grid (β:=1/(2*D.B)) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    linarith) (by unfold pulseCost; positivity)
    (by positivity) (fun s _ ↦ P.total_one s) (law_ae _ _) (fun q _ ↦ P.signal_cap E q)

end PMix.Reversal.Chain
