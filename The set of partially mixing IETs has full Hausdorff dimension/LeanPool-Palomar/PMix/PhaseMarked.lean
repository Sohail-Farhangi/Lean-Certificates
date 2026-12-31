module

public import PMix.PhaseChamber
public import PMix.PhaseNotTorsion
public import PMix.PhaseTracks

/-! # Weak limits of the phase data and the one-step rule -/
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

open PMix.Twist PMix.Sectors PMix.Isolation


variable {ρ σ : ProbabilityMeasure (Book (n+2))} {b : ℕ → ℕ} {M : ProbabilityMeasure ℝ}

def marked (U : Atlas n) (ω : ℕ → Fin U.L.m) (M : ProbabilityMeasure ℝ) (b : ℕ) :=
  M.map (record (U.roofAt ω b))

theorem tuned_limit (ht : Tendsto (marked U ω M ∘ b) atTop (𝓝 ρ)) :
    ∀ᵐ z ∂(ρ : Measure (Book (n+2))), Tuned z := by
  let E := {z : Book (n+2) | Tuned z}ᶜ
  have he : IsOpen E := tuned_closed.isOpen_compl
  change (ρ : Measure (Book (n+2))) E = 0
  by_contra hn
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht he
  obtain ⟨j,hj⟩ := (eventually_lt_of_lt_liminf ((pos_iff_ne_zero.mpr hn).trans_le h)).exists
  exact hj.ne' (tuned_map _ _)

theorem advance_marked (j : ℕ) :
    (marked U ω M j).map (U.advance (ω j)) = marked U ω M (j+1) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((M : Measure ℝ).map (record (U.roofAt ω j))).map (U.advance (ω j)) =
    (M : Measure ℝ).map (record (U.roofAt ω (j+1)))
  rw [Measure.map_map (U.advance_cont _).measurable (record_continuous _).measurable]
  exact congrArg (M : Measure ℝ).map (funext (U.advance_update ω j))

theorem advance_limit (ht : Tendsto (marked U ω M ∘ b) atTop (𝓝 ρ))
    (hs : Tendsto (fun j ↦ marked U ω M (b j+1)) atTop (𝓝 σ))
    {l : Fin U.L.m} (hl : Tendsto (ω ∘ b) atTop (𝓝 l)) :
    ρ.map (U.advance l) = σ := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht (U.advance_cont l)
  refine tendsto_nhds_unique (h.congr' ?_) hs
  have he : ∀ᶠ j in atTop, ω (b j) = l := hl ((isOpen_discrete {l}).mem_nhds rfl)
  filter_upwards [he] with j hj
  dsimp only [Function.comp_apply]
  rw [← hj,advance_marked]

end PMix.Reversal.Atlas
