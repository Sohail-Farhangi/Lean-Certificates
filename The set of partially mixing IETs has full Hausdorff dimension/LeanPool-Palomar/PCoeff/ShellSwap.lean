module

public import PCoeff.ShellCells

/-! # Independence of the choice of width gauge -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shell
open Radial Sector MeasureTheory.Measure Module
open scoped Matrix Classical
variable {k : ℕ} {s t : ℝ} {x y : Space k}
  {G F : Set (Space k × Space k)} {P Q : Space k × Space k → ℝ}
  {L M : Space k →ₗ[ℝ] ℝ} {H : Space k →ₗ[ℝ] Space k}
  {U V X Y : Set (Space k)} {m : ℝ}


theorem swap (hg : Stable G) (hp : Gauge G P) (hq : Gauge G Q) (n : ℤ) :
    cell G P Q n = dilate (2^n) ⁻¹' cell G Q P (-n) := by
  have ht : (0:ℝ) < 2^n := by positivity
  ext a
  change ((a ∈ G ∧ P a ∈ Ioc (1:ℝ) 2) ∧ 2^n * Q a ∈ Ioc (1:ℝ) 2) ↔
    ((dilate (2^n) a ∈ G ∧ Q (dilate (2^n) a) ∈ Ioc (1:ℝ) 2) ∧
      2^(-n) * P (dilate (2^n) a) ∈ Ioc (1:ℝ) 2)
  rw [hp.hom _ ht,hq.hom _ ht,zpow_neg,inv_mul_cancel_left₀ ht.ne']
  constructor
  · rintro ⟨⟨ha,h₁⟩,h₂⟩
    exact ⟨⟨hg.inv _ ht ha,h₂⟩,h₁⟩
  rintro ⟨⟨ha,h₁⟩,h₂⟩
  have hb := hg.inv _ (inv_pos.mpr ht) ha
  rw [cancel ht.ne'] at hb
  exact ⟨⟨hb,h₂⟩,h₁⟩

theorem same (hg : Stable G) (hp : Gauge G P) (hq : Gauge G Q) :
    volume (strip G P) = volume (strip G Q) := by
  rw [decompose hg hp hq,decompose hg hq hp,← (Equiv.neg ℤ).tsum_eq
    (fun n ↦ volume (cell G Q P n))]
  apply tsum_congr
  intro n
  rw [swap hg hp hq]
  exact (preserve k (by positivity : (2:ℝ)^n ≠ 0)).measure_preimage
    (cell_meas hg hq hp (-n)).nullMeasurableSet


end Shell
end PMix.Fixed
