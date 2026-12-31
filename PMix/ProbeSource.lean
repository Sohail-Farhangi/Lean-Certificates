module

public import PMix.ProbeHits

/-! # Reading a floor event through the inverse scan -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}



open PMix.Cuts PMix.Zip PMix.Variation

theorem hits_source {z : Plane} {S : Set (Fin (n+2) × ℝ)}
    (hz : z.1 ∈ piece (reversal (n+1)).top
      (total (height A h ω p) • (P.level p).width) I)
    (hy : z.2 ∈ Set.Ico 0 (unitHeight (height A h ω p) I)) :
    (source x (total (height A h ω p)) z).1 ∈ P.hits p S ↔
    (I,(total (height A h ω p))⁻¹*(⌊total (height A h ω p)*z.2⌋₊:ℝ)) ∈ S := by
  let a := total (height A h ω p)
  have ha : 0 < a := (P.regular.at_height p).pos
  have hu : a⁻¹*z.1 ∈ piece (reversal (n+1)).top (P.level p).width I := by
    rw [← piece_smul ha,mul_inv_cancel_left₀ ha.ne']
    exact hz
  have hv : a*z.2 ∈ Set.Ico 0 (height A h ω p I) :=
    ⟨mul_nonneg ha.le hy.1,(lt_inv_mul_iff₀ ha).mp hy.2⟩
  exact P.hits_at ((P.level p).floor_short hv)
    ((P.level p).flattened (p:=(a⁻¹*z.1,a*z.2)) P.norm hu hv).1

end PMix.Reversal.Chain
