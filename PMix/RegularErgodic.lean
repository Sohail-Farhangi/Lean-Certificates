module

public import PMix.DenseColumn

/-! # Ergodicity of the original exchanges with fine positive refinements -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Tree MeasureTheory Set Filter
open scoped Matrix
namespace PMix.Reversal

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

theorem Chain.ergodic (P : Chain x D δ σ h ω) :
    Ergodic (exchange (evenOrder n) x) μ := by
  have ht := exchange_preserves (evenOrder n) P.norm
  refine ⟨ht,PreErgodic.of_preimage_eq ht.quasiMeasurePreserving ?_⟩
  intro S hm hi
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hz : μ.real S = 0
  · left
    simpa using (measureReal_eq_zero_iff (measure_ne_top μ S)).mp hz
  right
  have hs := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
  have hb := D.two
  have hd := P.regular.rich.pos
  have hw := P.positive
  let c := μ.real S / 2 * (δ * σ / D.B)
  have hc : 0 < c := by unfold c; positivity
  have he (b : ℕ) : Nonempty (Tiles S c (P.mesh b)) := by
    have h₁ := P.regular.at_height b
    refine (P.level b).invariant_tiles (P.level (b+1)) P.norm h₁ (P.regular.at_height _)
      hd hw (by positivity) ?_ (P.refine_next b) hm hi hs
    rw [height_add]
    simpa [Window.segment,word,multiply] using (D.stretch (ω b)).grows _ h₁.nonneg
  have hl := tiles_lower (s := fun _ ↦ S) hc (fun _ ↦ hm) P.mesh_zero he hm.compl
  have ha : μ.real Sᶜ = 0 := by
    simp only [compl_inter_self,measureReal_empty,liminf_const] at hl
    exact le_antisymm (nonpos_of_mul_nonpos_right hl hc) measureReal_nonneg
  simpa using (measureReal_eq_zero_iff (measure_ne_top μ Sᶜ)).mp ha

theorem regular_ergodic (hx : x ∈ regularParameters n) :
    Ergodic (exchange (evenOrder n) x) μ := by
  obtain ⟨_,_,_,_,_,_,_,⟨P⟩⟩ := chain_exists hx
  exact P.ergodic

end PMix.Reversal
