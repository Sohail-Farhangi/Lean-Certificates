module

public import PCoeff.PlumeBins

/-! # The fixed profiles are measurable and have finite volume -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

variable {P : Plan k}

theorem bins_meas (k n : ℕ) : MeasurableSet (bins k n) := by
  have hx (m : Fin k) : Measurable (fun y : Joint k ↦ y.1 m) :=
    (measurable_pi_apply m).comp measurable_fst
  have hz (m : Fin k) : Measurable (fun y : Joint k ↦ y.2 m) :=
    (measurable_pi_apply m).comp measurable_snd
  simp only [bins,ofPred_exists,ofPred_and,ofPred_forall]
  exact MeasurableSet.iUnion fun v ↦ (MeasurableSet.iInter fun m ↦
    ((band_meas _).preimage (hx m)).inter ((band_meas _).preimage (hz m))).inter
      (MeasurableSet.const _)

theorem bins_finite (k n : ℕ) : volume (bins k n) < ∞ := by
  let w : Fin k → ℝ := fun _ ↦ 8*2^((k+1)*(n+1))
  have hl {s : ℝ} {v : Fin ((k+1)*(n+1))} (h : Band s v) :
      |s| ≤ 8*2^((k+1)*(n+1)) := h.high.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) v.isLt.le) (by norm_num))
  have hh : bins k n ⊆ chest w ×ˢ chest w := by
    rintro a ⟨v,hv,_⟩
    exact ⟨chest_in.mpr fun m ↦ hl (hv m).1,chest_in.mpr fun m ↦ hl (hv m).2⟩
  refine lt_of_le_of_lt (measure_mono hh) ?_
  rw [Measure.volume_eq_prod,Measure.prod_prod,chest_vol (x:=w) (fun _ ↦ by unfold w; positivity)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
