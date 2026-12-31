module

public import PMix.Depth
public import PMix.ChainFactors

/-! # One comparison error controls all return times at comparable scales -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Cuts
open MeasureTheory Filter
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}





theorem clock_transfer (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ p q : ℕ,
      2 * total (height A h ω p) ≤ (q:ℝ) → (q:ℝ) ≤ C * total (height A h ω p) →
      ∀ f : ℝ → ℝ, (P.level p).Names f → ∀ I,
        μ.real (failAt (exchange (evenOrder n) x) f (P.clock p I)) ≤
          K * μ.real (failAt (exchange (evenOrder n) x) f q) := by
  obtain ⟨N,hN,hs⟩ := P.short_blocks C
  obtain ⟨d,hd⟩ := P.common
  obtain ⟨e,he⟩ := P.depth C
  let r := fraction D δ σ (e+d)
  have hr : 0 < r := by
    have hδ := P.regular.rich.pos
    have hσ := P.positive
    have hb := D.two
    unfold r fraction
    positivity
  refine ⟨2*N/r,by positivity,?_⟩
  intro p q hlo hhi f hf I
  have hc := P.stable hd (he p q hhi) hf
  obtain ⟨b,hg,hu⟩ := hs p q hhi
  have hm : 0 < P.mesh p := ((P.level p).positive 0).trans_le ((P.level p).le_total 0)
  have hh := Cuts.Clock.count hg (mul_pos hr hm).le hu ((P.level p).inside_unit P.norm) hc
  refine ((P.level p).transfer P.norm ((P.level p).name_clock hf)
    (P.no_connections p) (P.all_fit hlo) I).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  unfold mesh at hh
  linarith only [hh]

end PMix.Reversal.Chain
