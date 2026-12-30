module

public import Sharp.WalshMixture
public import Sharp.BooleanDual
public import Mathlib.Probability.ProductMeasure

/-! # Combining the finite character laws without losing their marginals -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Sharp

abbrev CharacterBlocks := (i : ℕ) → Cube (blockAt i).n

def joinBlocks (ω : CharacterBlocks) (k : ℕ) : Bit :=
  if h : k.unpair.2 < (blockAt k.unpair.1).n then ω k.unpair.1 ⟨k.unpair.2,h⟩ else 0

theorem joinBlocks_meas : Measurable joinBlocks := by
  apply Measurable.of_eval
  intro k
  unfold joinBlocks
  by_cases h : k.unpair.2 < (blockAt k.unpair.1).n
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · simp only [dite_eq_right h]
    exact measurable_const

theorem joinBlocks_pair (ω : CharacterBlocks) (i : ℕ) (j : Fin (blockAt i).n) :
    joinBlocks ω (Nat.pair i j) = ω i j := by
  let pick (p : ℕ × ℕ) := if h : p.2 < (blockAt p.1).n then ω p.1 ⟨p.2,h⟩ else 0
  change pick (Nat.unpair (Nat.pair i j)) = _
  rw [Nat.unpair_pair]
  simp [pick]

theorem joinBlocks_wal (ω : CharacterBlocks) (i : ℕ) (x : Cube (blockAt i).n) :
    chi (insertBlock i x) (joinBlocks ω) = wal x (ω i) := by
  rw [chi_block]
  exact congrArg (wal x) (funext fun j => joinBlocks_pair ω i j)

theorem negative_boolean {s : ℝ} (hs : 2 < s) :
    ∃ ν : Measure BoolDual, IsProbabilityMeasure ν ∧
      ∀ g ∈ boolFamily s, (∫ ω, chi g ω ∂ν) = -alpha s := by
  let ρ := fun i => walLaw s (blockAt i)
  have : ∀ i, IsProbabilityMeasure (ρ i) := fun i => walLaw_prob hs (blockAt i)
  let μ := Measure.infinitePi ρ
  refine ⟨μ.map joinBlocks, ⟨?_⟩, ?_⟩
  · rw [Measure.map_apply joinBlocks_meas MeasurableSet.univ, Set.preimage_univ,measure_univ]
  · rintro g ⟨i,htag,x,hx,rfl⟩
    rw [integral_map joinBlocks_meas.aemeasurable (chi_meas _).aestronglyMeasurable]
    simp only [joinBlocks_wal]
    have h : Measurable (fun ω : CharacterBlocks => ω i) := measurable_pi_apply i
    rw [← integral_map (μ := μ) (f := wal x) h.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    unfold μ
    rw [Measure.infinitePi_map_eval]
    exact walLaw_integral hs (htag.trans (blockAt_spec i).1.le) x hx

end Sharp
