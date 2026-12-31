module

public import PCoeff.MosaicSum

/-! # Integrating an interval-row flag via its endpoints -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}


theorem tally_formula (hn : L.Nodup) (hf : ∀ i, i ∈ L)
    (hx : ∀ i, 0 < x i) (hg : MeasurableSet G) (z : Fin k → ℝ) :
    tally G L x (position L z) + ∑ i, z i * mass G (tip L x i) =
      (∑ i, z i) * mass G (∑ i, x i) := by
  have hh := telescope L hn x z (fun a b ↦ b * mass G a) 0 0
  have hu : L.toFinset = Finset.univ := by ext; simp [hf]
  simp only [zero_add,zero_mul,sub_zero,hu,spanLen_full hn hf] at hh
  rw [← hh,tally,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [mass_piece hg hx]
  unfold tip
  ring

theorem weight_formula (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hg : MeasurableSet G) (z : Fin k → ℝ) :
    weight p x z G =
      ∑ i, z i * (mass G (tip p.bottom x i) - mass G (tip p.top x i)) := by
  have ht := tally_formula hp.1 (fun i ↦ (hp.2.2 i).1) hx hg z
  have hb := tally_formula hp.2.1 (fun i ↦ (hp.2.2 i).2) hx hg z
  have he : tally G p.bottom x (dn p z) = -tally G p.bottom x (position p.bottom z) := by
    simp [tally,dn]
  simp_rw [mul_sub]
  rw [Edge.weight,he,Finset.sum_sub_distrib]
  unfold Suspend.up
  linarith only [ht,hb]

end Mosaic

end PMix.Fixed
