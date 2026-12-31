module

public import PCoeff.BeaconPeriod

/-! # Commutation at variable earlier iterates with disjoint images -/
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


theorem variable_bound (hp : p.Valid) (hx : ∀ i, 0 < x i) (n : ℕ) (s : ℝ) (m : ℝ → ℕ)
    (hg : G ⊆ base x)
    (hP : ∀ B, MeasurableSet B → B ⊆ base x →
      volume.real (((fun a ↦ (p.iet x)^[m a] a) ⁻¹' B) ∩ G) ≤ volume.real B) :
    volume.real (G ∩ {a | a ∈ fail (p.iet x) (m a) s}) ≤ 2 * volume.real (errorSet p x n s) := by
  let B := errorSet p x n s
  let F := fun a ↦ (p.iet x)^[m a] a
  have hb : B ⊆ base x := fun _ h ↦ h.1
  have he : G ∩ {a | a ∈ fail (p.iet x) (m a) s} ⊆ B ∪ (F ⁻¹' B ∩ G) := by
    rintro a ⟨ha,h⟩
    refine or_iff_not_imp_left.mpr fun hn ↦ ⟨⟨(hp.iet_mapsTo hx).iterate (m a) (hg ha),?_⟩,ha⟩
    exact fun hh ↦ h (changed (not_not.mp fun hh ↦ hn ⟨hg ha,hh⟩) hh)
  have h₁ : volume (B ∪ (F ⁻¹' B ∩ G)) ≠ ∞ :=
    measure_ne_top_of_subset (union_subset hb (inter_subset_right.trans hg)) (finite_base x)
  rw [two_mul]
  exact (measureReal_mono he h₁).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (hP B (err_meas hp hx n s) hb)))

end Beacon

end Harbor
end RankBand
end PMix.Fixed
