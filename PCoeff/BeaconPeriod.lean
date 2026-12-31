module

public import PCoeff.HarborPower
public import PCoeff.HarborSweep

/-! # Any fixed iterate has nearly periodic displacement with the same period -/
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

namespace Beacon
variable {A B G : Set ℝ} {P : ℝ → Prop}


def fail (T : ℝ → ℝ) (m : ℕ) (s : ℝ) : Set ℝ :=
  {a | T^[m] (a+s) ≠ T^[m] a + s}

theorem changed (ha : T^[n] a = a+s) (hb : T^[n] (T^[m] a) = T^[m] a+s) :
    T^[m] (a+s) = T^[m] a+s := by
  rw [← ha,← Function.iterate_add_apply,add_comm,Function.iterate_add_apply,hb]

theorem err_meas (hp : p.Valid) (hx : ∀ i, 0 < x i) (n : ℕ) (s : ℝ) :
    MeasurableSet (errorSet p x n s) := by
  have ht := (Mosaic.raw_preserves hp hx).measurable
  exact measurableSet_Ico.inter ((measurableSet_eq_fun (ht.iterate n)
    (measurable_id.add_const s)).compl)

theorem periodic (hp : p.Valid) (hx : ∀ i, 0 < x i) (m n : ℕ) (s : ℝ) :
    volume.real (base x ∩ fail (p.iet x) m s) ≤ 2 * volume.real (errorSet p x n s) := by
  let B := errorSet p x n s
  let D := base x
  have hb : B ⊆ D := fun _ h ↦ h.1
  have he : D ∩ fail (p.iet x) m s ⊆ B ∪ ((p.iet x)^[m] ⁻¹' B ∩ D) := by
    rintro a ⟨ha,h⟩
    refine or_iff_not_imp_left.mpr fun hn ↦ ⟨⟨(hp.iet_mapsTo hx).iterate m ha,?_⟩,ha⟩
    exact fun hh ↦ h (changed (not_not.mp fun hh ↦ hn ⟨ha,hh⟩) hh)
  have h₁ : volume (B ∪ ((p.iet x)^[m] ⁻¹' B ∩ D)) ≠ ∞ :=
    measure_ne_top_of_subset (union_subset hb inter_subset_right) (finite_base x)
  exact (measureReal_mono he h₁).trans ((measureReal_union_le _ _).trans_eq (by
    rw [pull (Mosaic.raw_preserves hp hx) (err_meas hp hx n s) hb,two_mul]))

end Beacon

end Harbor
end RankBand
end PMix.Fixed
