module

public import PMix.ApartMass

/-! # Nonconcentration of phase laws on the full-dimensional family,
given the single-tower spectral estimate -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window MeasureTheory Filter
open scoped Topology
namespace PMix.Cascade

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A} {ν : Measure ℝ} [IsFiniteMeasure ν] [NullSingletonClass ν]
    {p : ℕ} {c C : ℝ}

def Diffuse (ν : Measure ℝ) (H : ℕ → Row k) :=
    ∀ b : ℝ, 0 < b → ∃ τ > 0, ∀ᶠ N : ℕ in atTop,
      (ν.prod ν).real (closePairs H τ N) < b

theorem diffuse (r : Regular D δ h ω)
    (g : GridEstimate ν (height A h ω) p (D.η/2/2) (1/(2*D.B)) c C)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Ico 0 1) : Diffuse ν (height A h ω) := by
  intro b hb
  obtain ⟨ε,he,hsmall⟩ := few_near hν (half_pos hb)
  obtain ⟨τ,ht,ha⟩ := small_apart r g hc hC he (half_pos hb)
  refine ⟨τ,ht,?_⟩
  filter_upwards [ha] with N hn
  let V := closePairs (height A h ω) τ N
  let E := {z : ℝ × ℝ | z.1-z.2 ∈ apart ε}
  have h : V ⊆ (V ∩ E) ∪ Eᶜ := by
    intro z hz
    by_cases he : z ∈ E
    · exact .inl ⟨hz,he⟩
    exact .inr he
  exact (measureReal_mono h (measure_ne_top _ _)).trans_lt
    ((measureReal_union_le _ _).trans_lt ((add_lt_add hn hsmall).trans_eq (add_halves _)))

end PMix.Cascade
