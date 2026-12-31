module

public import PCoeff.Short

/-! # Typical logarithmic growth from volume comparisons alone -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}


variable {G : Gauge ι} {L : ℝ → Window ι X}

theorem Volumes.typical (V : Volumes μ G L) (D : Data G L) (u : ℝ)
    (M : Readable (L u)) : G.Typical G.rateCut := by
  refine ⟨fun _ hc ↦ G.upper_rate hc,?_⟩
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hb (G.rate_pos D))
  obtain ⟨hbc,hp⟩ := max_lt_iff.mp hc
  have h : Tendsto (fun n ↦ μ.real (block (L u) n 0 ⁻¹' G.short b n)) atTop (𝓝 0) := by
    apply concentrate (sub_pos.mpr hbc) (add_pos_of_pos_of_nonneg hp G.dpos)
      (fun _ ↦ measureReal_nonneg)
    intro H hH
    obtain ⟨N,hN⟩ := V.find_prefix D u M hc' _ (mul_pos V.pos hH)
    refine ⟨c*N+G.d,short_probability M hp.le ?_⟩
    intro i
    exact le_of_mul_le_mul_left ((V.below u N i (G.stall c N)).trans hN.le) V.pos
  have hh := h.const_mul V.hi
  rw [mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := 0)) hh
    (fun _ ↦ G.mass_nn _ _) (fun n ↦ V.above u n 0 _)

omit [IsProbabilityMeasure μ] in
theorem Mixing.readable {K : ℝ} {e : ℕ → ℝ} (M : Mixing μ W.letters K e) :
    Readable W :=
  fun n l E ↦ M.meas (cyl_block W n l E)

end Rare
end PMix.Fixed
