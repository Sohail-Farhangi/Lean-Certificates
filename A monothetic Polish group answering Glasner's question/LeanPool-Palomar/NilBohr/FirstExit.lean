module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith

/-!
# The real first-exit argument

The scalar topological step of Proposition 3.7 in Alweiss--Farhangi,
arXiv:2610.16605v4. First exit is taken at a real time, not rounded to
an integer. The sampling hypothesis is isolated explicitly from the
topological deduction.
-/

public section

namespace NilBohr

/-- A continuous function which reaches a level above its initial value has
a first real crossing, and stays below that level up to the crossing. -/
theorem exists_first_real_crossing (f : ℝ → ℝ) (hf : Continuous f)
    (ρ J : ℝ) (hstart : f 0 < ρ)
    (hcross : ∃ u ∈ Set.Icc (0 : ℝ) J, ρ ≤ f u) :
    ∃ T ∈ Set.Icc (0 : ℝ) J, f T = ρ ∧
      ∀ u ∈ Set.Icc (0 : ℝ) T, f u ≤ ρ := by
  classical
  let A : Set ℝ := Set.Icc 0 J ∩ {t : ℝ | f t = ρ}
  have hAcompact : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  have hAnonempty : A.Nonempty := by
    obtain ⟨u, hu, hfu⟩ := hcross
    have hroot := intermediate_value_Icc hu.1 hf.continuousOn ⟨hstart.le, hfu⟩
    obtain ⟨t, ht, hft⟩ := hroot
    exact ⟨t, ⟨⟨ht.1, ht.2.trans hu.2⟩, hft⟩⟩
  obtain ⟨T, hT, hmin⟩ := hAcompact.exists_isMinOn hAnonempty continuousOn_id
  refine ⟨T, hT.1, hT.2, ?_⟩
  intro u hu
  by_contra hbad
  have hfu : ρ < f u := lt_of_not_ge hbad
  have hroot := intermediate_value_Icc hu.1 hf.continuousOn ⟨hstart.le, hfu.le⟩
  obtain ⟨v, hv, hfv⟩ := hroot
  have hvA : v ∈ A := ⟨⟨hv.1, hv.2.trans (hu.2.trans hT.1.2)⟩, hfv⟩
  have hTv : T ≤ v := hmin hvA
  have huT : u = T := le_antisymm hu.2 (hTv.trans hv.2)
  rw [huT, hT.2] at hfu
  exact (lt_irrefl ρ) hfu

/-- A strict initial bound forces every first crossing to occur after the
prescribed initial time. -/
theorem first_real_crossing_after_initial_interval (f : ℝ → ℝ) (hf : Continuous f)
    (ρ J T₀ : ℝ) (hstart : f 0 < ρ)
    (hinitial : ∀ t ∈ Set.Icc (0 : ℝ) T₀, f t < ρ)
    (hcross : ∃ u ∈ Set.Icc (0 : ℝ) J, ρ ≤ f u) :
    ∃ T ∈ Set.Icc (0 : ℝ) J, T₀ < T ∧ f T = ρ ∧
      ∀ u ∈ Set.Icc (0 : ℝ) T, f u ≤ ρ := by
  obtain ⟨T, hT, hlevel, hbefore⟩ := exists_first_real_crossing f hf ρ J hstart hcross
  refine ⟨T, hT, ?_, hlevel, hbefore⟩
  by_contra hbad
  have hsmall := hinitial T ⟨hT.1, le_of_not_gt hbad⟩
  rw [hlevel] at hsmall
  exact (lt_irrefl ρ) hsmall

/-- The omitted-color contradiction using a first *real* crossing. The
sampling hypothesis need only hold for curves stopped exactly at the first
crossing, and its sample range is explicitly `0,...,floor(T)`. -/
theorem no_real_excursion_of_omitted_color {Color : Type*}
    (f : ℝ → ℝ) (hf : Continuous f) (ρ J T₀ : ℝ)
    (hstart : f 0 < ρ)
    (hinitial : ∀ t ∈ Set.Icc (0 : ℝ) T₀, f t < ρ)
    (color : ℕ → Color) (omitted : Color)
    (hsample : ∀ T ∈ Set.Icc (0 : ℝ) J, T₀ < T → f T = ρ →
      (∀ u ∈ Set.Icc (0 : ℝ) T, f u ≤ ρ) →
      ∃ j : ℕ, j ≤ Nat.floor T ∧ color j = omitted)
    (homit : ∀ j : ℕ, j ≤ Nat.floor J → color j ≠ omitted) :
    ∀ t ∈ Set.Icc (0 : ℝ) J, f t < ρ := by
  intro t ht
  by_contra hbad
  have hcross : ∃ u ∈ Set.Icc (0 : ℝ) J, ρ ≤ f u := ⟨t, ht, le_of_not_gt hbad⟩
  obtain ⟨T, hT, hlarge, hlevel, hbefore⟩ :=
    first_real_crossing_after_initial_interval f hf ρ J T₀ hstart hinitial hcross
  obtain ⟨j, hj, hcolor⟩ := hsample T hT hlarge hlevel hbefore
  exact homit j (hj.trans (Nat.floor_mono hT.2)) hcolor

end NilBohr
