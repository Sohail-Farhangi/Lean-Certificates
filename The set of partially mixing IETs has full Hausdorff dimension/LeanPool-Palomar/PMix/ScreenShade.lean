module

public import PMix.ScreenBins

/-! # Eventual full weight at every interior off-diagonal point -/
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

namespace Screen
variable {x : ℝ}


theorem full_shade {d : Plane} (hx : 0 < x) (hd : d ≠ 0)
    (hl : 0 < x + d.2) (hh : x + d.2 < H) :
    ∀ᶠ N in atTop, shade N (lo N (which N x)) (hi N (which N x)) H d = 1 := by
  have hp : 0 < clearance x x H d :=
    lt_min (norm_pos_iff.mpr hd) (lt_min hl (sub_pos.mpr hh))
  have hc : Tendsto (fun N ↦ clearance (lo N (which N x)) (hi N (which N x)) H d)
      atTop (𝓝 (clearance x x H d)) := by
    unfold clearance
    exact tendsto_const_nhds.min (((lo_lim hx).add_const _).min
      (tendsto_const_nhds.sub ((hi_lim hx).add_const _)))
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt hc hp] with N hN h
  apply min_eq_left
  rw [← div_le_iff₀' (Nat.cast_pos.mpr hN : (0:ℝ) < N),one_div]
  exact h.le.trans (le_max_right _ _)

end Screen
end Admitted
end PMix.Reversal.Atlas
