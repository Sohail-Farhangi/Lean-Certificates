module

public import PMix.ScreenOne
public import PMix.ScreenShade

/-! # The combined cutoff eventually equals the off-diagonal indicator -/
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


def apartWeight (q : Graph) : ℝ := if q.1 ≠ q.2 then 1 else 0

theorem mapartWeight : Measurable apartWeight :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd).compl
    measurable_const measurable_const

include A in
theorem cover_full (h₁ : q.1 ∈ domain u.val.1.1 u.val.1.2)
    (h₂ : q.2 ∈ domain u.val.1.1 u.val.1.2)
    (hx : 0 < q.1.2) (hy : 0 < q.2.2) :
    ∀ᶠ N in atTop, cover u N q = apartWeight q := by
  by_cases hq : q.1 = q.2
  · refine .of_forall fun N ↦ ?_
    rw [apartWeight,ite_eq_right (not_not.mpr hq),cover]
    exact Finset.sum_eq_zero fun i _ ↦ tinted_diag _ _ _ _ _ _ _ _ hq
  obtain ⟨I,hI,hI'⟩ := h₁
  obtain ⟨K,hK,hK'⟩ := h₂
  have he : q.1.2 + (displacement q).2 = q.2.2 := add_sub_cancel _ _
  have hd : displacement q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have hs := full_shade (H := u.val.1.2 K) hx hd (by rw [he]; exact hy)
    (by rw [he]; exact hK'.2)
  filter_upwards [eventually_gt_atTop 0,included hx,(hi_lim hx).eventually (gt_mem_nhds hI'.2),
    hs] with N hN hl hr hn
  let i : Patch n := ((I,K),which N q.1.2)
  have hm : i ∈ book u N := book_mem.mpr ⟨hl,hr⟩
  have hz (l : Patch n) (_ : l ∈ book u N) (he : l ≠ i) : weight u N l q = 0 :=
    Classical.byContradiction (fun h ↦ he (unique A hN hx.le hI hK h))
  rw [cover,Finset.sum_eq_single_of_mem i hm hz,apartWeight,ite_eq_left hq]
  have ht : q.1.2 ∈ Ico (lo N i.2) (hi N i.2) := (bin hN hx.le).mpr rfl
  exact (ite_eq_left (show _ ∧ _ ∧ _ from ⟨hI,hK,ht⟩)).trans hn

end Screen
end Admitted
end PMix.Reversal.Atlas
