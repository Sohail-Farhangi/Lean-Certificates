module

public import PCoeff.Product
public import PCoeff.Typical

/-! # A cylinder mixing criterion with geometric input -/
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
namespace Volumes
variable (V : Volumes μ G L) (u : ℝ)


structure Local (μ : Measure X) (W : Window ι X) (e : ℕ → ℝ) : Prop where
  readable : Readable W
  nonneg : ∀ n, 0 ≤ e n
  decay : Tendsto e atTop (𝓝 0)
  memory : ∀ {a b c d U V}, Cylinder W.letters a b U → Cylinder W.letters c d V →
    ∀ n (w : Word ι n), b < c-n →
    let E := atom W (c-n) w
    |μ.real (U ∩ V ∩ E) * μ.real E - μ.real (U ∩ E) * μ.real (V ∩ E)| ≤
      e n * μ.real (V ∩ E) * μ.real E

variable {e : ℕ → ℝ}

omit [IsProbabilityMeasure μ] in
theorem of_local (h : Local μ (L u) e) : Memory μ (L u) V.minor e := by
  refine ⟨lt_min zero_lt_one (div_pos (pow_pos V.pos _) V.pos'), min_le_left _ _,
    h.nonneg,h.decay,?_,V.atom_pos u,?_,h.memory⟩
  · intro a b U hU
    obtain ⟨E,rfl⟩ := realize (L u) hU le_rfl (right_size a b)
    exact h.readable _ _ _
  intro c d T hT n w
  have hi := (V.product u (cyl_atom (c-n) w) hT (by omega)).1
  rw [inter_comm,mul_right_comm] at hi
  exact hi

theorem mixing [Countable ι] (h : Local μ (L u) e) :
    Mixing μ (L u).letters V.K (best μ (L u)) := by
  have M := V.of_local u h
  refine ⟨le_max_left _ _,best_nn μ (L u),M.mixes,M.meas,?_,fun g ↦ best_sep μ (L u) g⟩
  exact fun hU hT hg ↦ (V.product u hU hT hg).2

end Volumes

end Rare
end PMix.Fixed
