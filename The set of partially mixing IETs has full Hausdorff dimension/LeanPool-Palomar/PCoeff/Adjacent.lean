module

public import PCoeff.Rectangle

/-! # Uniform product bounds on adjacent blocks -/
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


omit [IsProbabilityMeasure μ] in
theorem adjacent {m n : ℕ} (E : Set (Word ι m)) (F : Set (Word ι n)) (l : ℤ) :
    let U := block (L u) m l ⁻¹' E
    let T := block (L u) n (l+m) ⁻¹' F
    V.lo^2 * μ.real U * μ.real T ≤ V.hi * μ.real (U ∩ T) ∧
      V.lo * μ.real (U ∩ T) ≤ G.K * V.hi^2 * μ.real U * μ.real T := by
  dsimp only
  obtain ⟨J,hJ,he⟩ := rectangle (L u) E F l
  have hb := right_mem_Icc.mpr G.ab.le
  rw [hJ]
  constructor
  · refine le_trans ?_ ((G.mass_lower (J := J) (E := E) (F := F) hb
      (fun a ha b hF ↦ (he a b).mpr ⟨ha,hF⟩)).trans (V.above u _ l J))
    refine le_trans ?_ (mul_le_mul (V.below u _ l E) (V.below u _ (l+m) F)
      (mul_nonneg V.pos.le measureReal_nonneg) (G.mass_nn _ _))
    apply le_of_eq
    ring
  refine (V.below u _ l J).trans ((G.mass_upper (E := E) (F := F) hb
    (fun a b h ↦ (he a b).mp h)).trans ?_)
  rw [mul_assoc G.K]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (V.above u _ l E) (V.above u _ (l+m) F)
    (G.mass_nn _ _) (mul_nonneg V.pos'.le measureReal_nonneg))
      (zero_le_one.trans G.K_ge)).trans_eq ?_
  ring

include V in
omit [IsProbabilityMeasure μ] in
theorem atom_pos (l : ℤ) {n : ℕ} (w : Word ι n) : 0 < μ.real (atom (L u) l w) := by
  have h := V.above u n l {w}
  have hs := G.sums (right_mem_Icc.mpr G.ab.le) ({w} : Set (Word ι n))
  have h' := hs.tsum_pos (G.term_nn _ _) w (by simpa [Gauge.term] using G.wt_pos G.b w)
  exact pos_of_mul_pos_right (lt_of_lt_of_le h' h) V.pos'.le

end Volumes

end Rare
end PMix.Fixed
