module

public import PMix.ScreenBins

/-! # At most one term contributes at each point of the chart -/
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


theorem weight_mask (u : U.states ω) (N : ℕ) (i : Patch n) : Mask (weight u N i) :=
  tinted_mask measurable_snd _ _ _ _ _ _ _

theorem mcover (u : U.states ω) (N : ℕ) : Measurable (cover u N) :=
  Finset.measurable_fun_sum _ fun i _ ↦ (weight_mask u N i).meas

theorem active {i : Patch n} (h : weight u N i q ≠ 0) :
    q.1.1 ∈ piece (reversal (n+1)).top u.val.1.1 i.1.1 ∧
    q.2.1 ∈ piece (reversal (n+1)).top u.val.1.1 i.1.2 ∧
    q.1.2 ∈ Ico (lo N i.2) (hi N i.2) := by
  by_contra he
  apply h
  simp only [weight,tintLimit,tinted,ite_eq_right he]

include A in
theorem unique {i : Patch n} (hN : 0 < N) (hx : 0 ≤ q.1.2)
    (h₁ : q.1.1 ∈ piece (reversal (n+1)).top u.val.1.1 I)
    (h₂ : q.2.1 ∈ piece (reversal (n+1)).top u.val.1.1 K)
    (h : weight u N i q ≠ 0) : i = ((I,K),which N q.1.2) := by
  obtain ⟨ha,hb,hc⟩ := active h
  have he := reversal_valid (n+1)
  exact Prod.ext (Prod.ext
    (piece_unique (A.layout u).pos ha h₁ (he.2.2 _).1 (he.2.2 _).1)
    (piece_unique (A.layout u).pos hb h₂ (he.2.2 _).1 (he.2.2 _).1))
    ((bin hN hx).mp hc).symm

include A in
theorem cover_bound (h₁ : q.1 ∈ domain u.val.1.1 u.val.1.2)
    (h₂ : q.2 ∈ domain u.val.1.1 u.val.1.2) (N : ℕ) : |cover u N q| ≤ 1 := by
  rcases N.eq_zero_or_pos with rfl|hN
  · simp [cover,book]
  obtain ⟨I,hI,hx⟩ := h₁
  obtain ⟨K,hK,_⟩ := h₂
  let i : Patch n := ((I,K),which N q.1.2)
  have hz (l : Patch n) (he : l ≠ i) : weight u N l q = 0 :=
    Classical.byContradiction (fun h ↦ he (unique A hN hx.1 hI hK h))
  by_cases hi : i ∈ book u N
  · rw [cover,Finset.sum_eq_single_of_mem i hi (fun l _ ↦ hz l)]
    exact (weight_mask _ _ _).bound _
  rw [cover,Finset.sum_eq_zero (fun l hl ↦ hz l (by rintro rfl; contradiction))]
  simp

end Screen
end Admitted
end PMix.Reversal.Atlas
