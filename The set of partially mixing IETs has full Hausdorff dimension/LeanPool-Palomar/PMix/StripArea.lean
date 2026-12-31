module

public import PMix.StripLevels
public import PMix.StripWidth
public import PMix.LevelAlphabet

/-! # The selected copy carries a definite proportion of area -/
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
variable {m s a : ℕ} {α β : ℝ} {R : Finset ℕ} {E : Set ℝ} {d : ℤ}


include A in
theorem strip_area (ha : 0 ≤ α) (hb : α < β) :
    ∃ c > 0, ∀ᶠ j in atTop, c ≤
      (U.stage ω (j+1)).width 0 * ((levels (U.scaleAt ω j) α β).card:ℝ) := by
  have hd : 0 < D.B := lt_of_lt_of_le (by norm_num) D.two
  have hl : 0 < (β-α)/2 := half_pos (sub_pos.mpr hb)
  have hσ := U.family.H.positive
  refine ⟨(β-α)/2 * (U.family.δ / D.B),mul_pos hl (div_pos hσ hd),?_⟩
  filter_upwards [(A.scale_top.const_mul_atTop (sub_pos.mpr hb)).eventually
    (eventually_ge_atTop 2)] with j hj
  have hc : U.family.δ / D.B ≤ U.scaleAt ω j * (U.stage ω (j+1)).width 0 :=
    A.chain.copy_scale j 0
  apply (mul_le_mul_of_nonneg_left hc hl.le).trans
  rw [← mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_left (many_levels (A.scale_pos j) ha hj)
    ((U.stage ω _).positive _).le

theorem less_roof : (r:ℝ)/U.scaleAt ω j < U.rAt ω j I ↔ r < A.chain.clock j I := by
  change (r:ℝ)/U.scaleAt ω j < (U.scaleAt ω j)⁻¹ * U.roofAt ω j I ↔ _
  rw [div_eq_inv_mul,mul_lt_mul_iff_right₀ (inv_pos.mpr (A.scale_pos j)),
    ← Nat.cast_lt (α := ℝ) (m := r) (n := A.chain.clock j I),A.chain.clock_eq]
  rfl

theorem strip_inside (h : β < u.val.1.2 I) (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    ∀ᶠ j in atTop, ∀ r ∈ levels (U.scaleAt ω (b j)) α β, r < A.chain.clock (b j) I := by
  filter_upwards [(tendsto_pi_nhds.mp hb.fst_nhds.snd_nhds I).eventually (lt_mem_nhds h)]
    with j hj
  intro r hr
  exact A.less_roof.mp (((levels_iff (A.scale_pos _)).mp hr).2.trans hj)

end Admitted
end PMix.Reversal.Atlas
