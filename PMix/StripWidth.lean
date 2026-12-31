module

public import PMix.StampTrial
public import PMix.PickScale
public import PMix.StageBound

/-! # A uniform area bound for a copied strip in the next tower -/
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


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}


theorem copy_at (s : ℕ) (I J : Fin (n+2)) :
    ∃ u, P.parts.embeds s (s+1) J u I := by
  obtain ⟨u,hu⟩ := P.full s J I
  exact ⟨u,P.parts.occ_embeds (Nat.le_succ _) hu⟩

theorem copy_scale (s : ℕ) (J : Fin (n+2)) :
    σ / D.B ≤ total (height A h ω s) * (P.level (s+1)).width J := by
  have hD := D.two
  rw [div_le_iff₀ (by linarith : 0 < D.B),mul_comm _ D.B,← mul_assoc]
  have hg := scale_up P.regular s 1
  rw [pow_one] at hg
  exact ((P.level _).mass_column P.norm (P.regular.at_height _) P.positive J).trans
    (mul_le_mul_of_nonneg_right hg ((P.level _).positive _).le)

end PMix.Reversal.Chain
