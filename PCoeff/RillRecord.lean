module

public import PCoeff.WakeExtract

/-! # A small flow error supplies an actual return word -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed









namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Rill
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Prism.Shape Traverse.Region Return
variable {M₀ : List (Arrow (Fin k))} {J D n₁ : ℕ}

variable {v₁ v₂ : Fin k → ℝ} {m₀ : ℕ}


theorem record_time (hR : Room m x z d g) (hc : Calibrated Z hm K)
    (hK : 0 < K) (hμ : μ.real Set.univ = 1)
    (hs : |s| ≤ d) (ht : 0 < t) (he : error W s t < 1) :
    ∃ w, Edge.cost (height p z) w = t := by
  have h₀ := hc _ (seek_meas W s t)
  rw [seek_mass W hμ] at h₀
  by_contra! hn
  have hh (i : Fin k) : (Defect.cell Z hm i).pull (seek W s t) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨u,y⟩ ⟨⟨hu,hy⟩,hq⟩
    change u ∈ Ico 0 (x i) at hu
    change y ∈ Ico 0 (height p z i) at hy
    change P (L p x i+u) y ∈ seek W s t at hq
    rw [height_roof] at hy
    rcases lt_or_ge y (L p z i) with h|h
    · obtain ⟨v,hv⟩ := hR.read_low Z hs ht hu ⟨hy.1,h⟩ hq
      exact hn v hv.2.2.2.2
    obtain ⟨v,hv⟩ := hR.read_high Z hs ht hu ⟨h,hy.2⟩ hq
    exact hn v hv.2.2.2.2
  simp only [hh,measureReal_empty,Finset.sum_const_zero] at h₀
  exact (mul_pos hK (sub_pos.mpr he)).ne' h₀

end Rill
end Riding
end Defect
end PMix.Fixed
