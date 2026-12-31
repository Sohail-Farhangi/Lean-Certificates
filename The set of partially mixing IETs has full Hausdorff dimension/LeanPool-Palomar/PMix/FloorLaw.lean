module

public import PMix.FloorExpansion
public import PMix.Turn

/-! # The normalized spectral estimates for a concrete floor -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



def floorLaw (p : ℕ) (I : Fin (n+2)) (a : ℕ) :=
    law (rep (evenOrder n) P.norm) (event ((P.level p).floorSet I a))

instance finite_law (p : ℕ) (I : Fin (n+2)) (a : ℕ) :
    IsFiniteMeasure (P.floorLaw p I a) := by unfold floorLaw; infer_instance

theorem floor_support (p : ℕ) (I : Fin (n+2)) (a : ℕ) :
    ∀ᵐ t ∂P.floorLaw p I a, t ∈ Set.Ico (0:ℝ) 1 := law_ae _ _

theorem floor_grid (ha : a < P.clock p I) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ Cascade.GridEstimate (P.floorLaw p I a)
      (height A h ω) p (D.η/2/2) (1/(2*D.B)) c C := by
  have hη := D.rad
  have hb := D.two
  obtain ⟨K,τ,b,hf⟩ := P.factors (show 0 < D.η/2/2 by positivity) p
  obtain ⟨R,hr,hm⟩ := P.row_cap p
  have h₁ := (hf 0).K_pos
  have h₂ := (hf 0).τ_pos
  have h₃ := (hf 0).weight
  have hp := pulse_law (ν:=P.floorLaw p I a) (turn_meas _) (turn_time _)
    le_rfl (fun j _ ↦ (P.regular.at_height j).pos) (P.expands ha) hf
  have hl := hp.grid (β:=1/(2*D.B)) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]
    linarith) (by unfold pulseCost; positivity)
    hr (fun s _ ↦ P.total_one s) (P.floor_support p I a) hm
  exact ⟨_,_,by unfold lossRate; positivity,by unfold gridCost pulseCost; positivity,hl⟩

end PMix.Reversal.Chain
