module

public import PMix.AttainGap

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


include P in
theorem attain_gap :
    ∃ z < (1:ℝ), ∀ r : ℝ, AttainsNear (exchange (evenOrder n) x) r → r ≤ z := by
  obtain ⟨ε,R,he,_,hm⟩ := P.blocks_move
  obtain ⟨p,hp,l,hl⟩ := (hm.and P.fits_often).exists
  refine ⟨1-ε/2,by linarith,fun r ha ↦ ?_⟩
  apply AttainsNear.gap (exchange_preserves _ P.norm) (P.block_meas (P.fits_small hl 0)) _ ha
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (R * total (height A h ω p)))] with q hq
  exact hp l hl 0 q hq

end PMix.Reversal.Chain
