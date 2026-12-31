module

public import PMix.MoveEvent
public import PMix.ApproxName

/-! # Uniform failure of rigidity of measurable indicators -/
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


include P in
theorem move_set {e : ℝ} (he : 0 < e) :
    ∃ ε > 0, ∀ E : Set ℝ, MeasurableSet E → ∀ j : ℕ,
      e < μ.real (failAt (exchange (evenOrder n) x) (flag E) j) →
      ∀ᶠ q : ℕ in atTop, ε < μ.real (failAt (exchange (evenOrder n) x) (flag E) q) := by
  obtain ⟨ε,hε,hm⟩ := P.move_floor_union (half_pos he)
  refine ⟨ε/2,half_pos hε,?_⟩
  intro E hE j hj
  obtain ⟨p,F,hs,hF,hf,ha⟩ := P.approximate hE (lt_min (show 0 < e/4 by positivity)
    (show 0 < ε/4 by positivity))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha
  have ht := exchange_preserves (evenOrder n) P.norm
  filter_upwards [hm p F hs hF hf j (by
    linarith only [hj,h₁,fail_compare ht hE hF j])] with q hq
  rw [mismatch_comm] at h₂
  linarith only [hq,h₂,fail_compare ht hF hE q]

end PMix.Reversal.Chain
