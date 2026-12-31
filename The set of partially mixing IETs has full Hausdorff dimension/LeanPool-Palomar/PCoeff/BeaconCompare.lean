module

public import PCoeff.BeaconPeriod

/-! # Any relative endpoint offset has a uniformly small change under translation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

open Prism.Hinge.Strand
namespace Beacon
variable {A B G : Set ℝ} {P : ℝ → Prop}


def change (T : ℝ → ℝ) (m : ℕ) (b s : ℝ) : Set ℝ :=
  {a | T^[m] (a+b+s) - T^[m] (a+s) ≠ T^[m] (a+b) - T^[m] a}

theorem shift_diff (a b : ℝ) (hl : a ∉ fail T m s) (hr : a+b ∉ fail T m s) :
    a ∉ change T m b s := by
  simp only [fail,change,mem_ofPred_eq,not_not] at *
  rw [hr,hl,add_sub_add_right_eq_sub]

theorem compare (hp : p.Valid) (hx : ∀ i, 0 < x i) (m n : ℕ) (b s : ℝ) :
    volume.real {a | a ∈ base x ∧ a+b ∈ base x ∧ a ∈ change (p.iet x) m b s} ≤
      4*volume.real (errorSet p x n s) := by

  let D := base x ∩ fail (p.iet x) m s
  let E := (fun a ↦ a+b) ⁻¹' D
  have hv : volume D ≠ ∞ := measure_ne_top_of_subset inter_subset_left (finite_base x)
  have he : volume E = volume D := measure_preimage_add_right _ _ _
  have he' : volume (D ∪ E) ≠ ∞ := (measure_union_lt_top hv.lt_top (he ▸ hv.lt_top)).ne
  have hsub : {a | a ∈ base x ∧ a+b ∈ base x ∧ a ∈ change (p.iet x) m b s} ⊆ D ∪ E := by
    rintro a ⟨ha,hb,h⟩
    refine or_iff_not_imp_left.mpr fun hn ↦ ⟨hb,?_⟩
    exact of_not_not (fun hn' ↦ shift_diff a b (fun ht ↦ hn ⟨ha,ht⟩) hn' h)
  have hb : volume.real E = volume.real D := congrArg ENNReal.toReal he
  have ha : volume.real D ≤ 2*volume.real (errorSet p x n s) := periodic hp hx m n s
  exact (measureReal_mono hsub he').trans ((measureReal_union_le _ _).trans (by
    linarith only [ha,hb]))

end Beacon

end Harbor
end RankBand
end PMix.Fixed
