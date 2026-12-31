module

public import PMix.StripGaps
public import PMix.StripLevels
public import PMix.ProbeFloor

/-! # A continuous cutoff for displacements that keep a strip inside a column -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


open PMix.Reversal.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}


def clearance (α β H : ℝ) (d : Plane) : ℝ :=
  min ‖d‖ (min (α+d.2) (H-(β+d.2)))

def shade (N : ℕ) (α β H : ℝ) (d : Plane) : ℝ :=
  min 1 ((N:ℝ) * max 0 (clearance α β H d))

theorem shade_cont (N : ℕ) :
    Continuous (fun y : ℝ × ℝ × ℝ × Plane ↦ shade N y.1 y.2.1 y.2.2.1 y.2.2.2) := by
  unfold shade clearance
  fun_prop

theorem shade_le (N : ℕ) (α β H : ℝ) (d : Plane) :
    |shade N α β H d| ≤ 1 := by
  unfold shade
  rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)))]
  exact min_le_left _ _

theorem shade_safe {d : Plane} (h : shade N α β H d ≠ 0) :
    0 < ‖d‖ ∧ 0 < α+d.2 ∧ β+d.2 < H := by
  have h₀ : 0 < clearance α β H d := by
    by_contra! he
    exact h (by simp [shade,max_eq_left he])
  rw [clearance,lt_min_iff,lt_min_iff,sub_pos] at h₀
  exact h₀

theorem shade_diag (N : ℕ) (α β H : ℝ) : shade N α β H 0 = 0 := by
  by_contra hn
  simpa only [norm_zero,lt_self_iff_false] using (shade_safe hn).1

theorem mdisplacement : Measurable displacement := measurable_snd.sub measurable_fst

theorem shade_m (N : ℕ) (α β H : ℝ) :
    Measurable (fun z ↦ shade N α β H (displacement z)) :=
  (shade_cont N).measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk mdisplacement)))

end Admitted
end PMix.Reversal.Atlas
