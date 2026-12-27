module
public import Revision.UProcess
public import Katznelson.Banach

/-! Positive orbit densities with the counting normalization of Section 3. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped ENNReal BoundedContinuousFunction

open Lifting
variable (Z : Process)
def orbit (A : Set Z.Y) (x : Z.Y) := {i : ℤ | Z.R i x ∈ A}

def frac (A : Set Z.Y) (n : ℕ) (x : Z.Y) :=
  ((n:ℝ)+1)⁻¹ * ∑ i ∈ Finset.range (n+1),
    (Z.R (i:ℤ) ⁻¹' A).indicator (1 : Z.Y → ℝ) x

theorem frac_count (A : Set Z.Y) (n : ℕ) (x : Z.Y) :
    frac Z A n x = ((offsets (orbit Z A x) 0 n).card:ℝ) / ((n:ℝ)+1) := by
  classical
  rw [frac,div_eq_inv_mul]
  congr 1
  simp only [Set.indicator,Pi.one_apply,Finset.sum_boole]
  unfold offsets orbit
  simp

theorem between (A : Set Z.Y) (n : ℕ) (x : Z.Y) :
    0 ≤ frac Z A n x ∧ frac Z A n x ≤ 1 := by
  classical
  rw [frac_count]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
    (Finset.card_range (n+1)).le

theorem analyze {A : Set Z.Y} (ha : MeasurableSet A) (n : ℕ) :
    Integrable (frac Z A n) Z.μ ∧ (∫ x, frac Z A n x ∂Z.μ) = Z.μ.real A := by
  have hi (i : ℕ) : Integrable ((Z.R i ⁻¹' A).indicator (1 : Z.Y → ℝ)) Z.μ :=
    (integrable_const 1).indicator ((Z.mp _).measurable ha)
  constructor
  · exact (integrable_finsetSum _ fun i _ => hi i).const_mul _
  unfold frac
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_indicator_one ((Z.mp _).measurable ha),
    (Z.mp _).measureReal_preimage ha.nullMeasurableSet]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    inv_mul_cancel_left₀ (by positivity)]

end Katznelson.Correspondence
end
