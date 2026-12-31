module

public import PMix.ChartTarget

/-! # Null lines for any countable coordinate field -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem generic_line (K : Subfield ℝ) [Countable K] (t : ℝ) :
    ∀ᵐ x : ℝ, x+t ∉ K := by
  rw [ae_iff]
  refine measure_mono_null ?_ ((countable_range (fun a : K ↦ (a : ℝ)-t)).measure_zero volume)
  intro x hx
  have h : x+t ∈ K := not_not.mp hx
  exact ⟨⟨x+t,h⟩,add_sub_cancel_right x t⟩

theorem generic_plane (K : Subfield ℝ) [Countable K] (t : ℝ) :
    ∀ᵐ p : Plane, p.1 ∉ K ∧ p.2+t ∉ K := by
  rw [Measure.volume_eq_prod]
  have h : ∀ᵐ x : ℝ, x ∉ K := by simpa only [add_zero] using generic_line K 0
  exact (Measure.quasiMeasurePreserving_fst.ae h).and
    (Measure.quasiMeasurePreserving_snd.ae (generic_line K t))

end PMix.Reversal
