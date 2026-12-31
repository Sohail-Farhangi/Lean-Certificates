module

public import PMix.CoreScale
public import PMix.ProbeMass

/-! # The scale of the variable-lag test -/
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



variable {j : ℕ} {ε F G : ℝ}

theorem window_scale {S : ℝ} (he : 0 < ε) (hf : 0 < F) (hg : 0 < G) (hs : 0 < S)
    (hl : F*S ≤ l) (hj : (j:ℝ) ≤ G*S) {t : ℝ} (ht : t ∈ Motion.window l j ε) :
    ε/(8*G) ≤ Rounding.error t*S ∧ Rounding.error t*S ≤ 1/(ε*F) := by
  have hp : (0:ℝ) < l := (mul_pos hf hs).trans_le hl
  have h := window_bounds (Nat.cast_pos.mp hp) ht
  have ha : 0 ≤ Rounding.error t := abs_nonneg _
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h.1,mul_le_mul_of_nonneg_right hj ha]
  rw [le_div_iff₀ (by positivity)]
  linarith only [h.2,mul_le_mul_of_nonneg_right hl (mul_nonneg he.le ha)]

include P in
theorem probe_hits (he : 0 < ε) (hf : 0 < F) (hg : 0 < G) :
    ∃ d M : ℕ, ∀ p N : ℕ, d ≤ p → p+M ≤ N → ∀ l j : ℕ,
      F*total (height A h ω p) ≤ l → (j:ℝ) ≤ G*total (height A h ω p) →
      ∀ t ∈ Motion.window l j ε,
        (D.a/16) * ↑(N-p) ≤ weight (fault (height A h ω) (D.η/2) t) p N := by
  obtain ⟨d,hd⟩ := P.regular.windows (ε/(8*G)) (1/(ε*F)) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hd
  refine ⟨d,M,?_⟩
  intro p N hp hn l j hl hj t ht
  obtain ⟨ha,hb⟩ := window_scale he hf hg (P.regular.at_height p).pos hl hj ht
  have h₁ := hM (N-p) (by omega) p hp (t-round t) ha hb
  refine le_trans ?_ (h₁.le.trans (from_hits (P.fault_wrap t) (by omega)))
  exact mul_le_mul_of_nonneg_right (by linarith [D.frac]) (Nat.cast_nonneg _)

end PMix.Reversal.Chain
