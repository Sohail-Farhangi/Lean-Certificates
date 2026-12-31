module

public import PMix.SeenPanel
public import PMix.SeenMarginals

/-! # Every geometric graph limit has both area marginals -/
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



variable {k : ℕ → ℕ} {J : ProbabilityMeasure Graph}

theorem panel_limit (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    Tendsto (fun j ↦ panel U ω (b j)) atTop (𝓝 (A.sheet u)) :=
  tendsto_of_forall_isClosed_limsup_real_le' fun _ hE ↦
    (A.panel_mass hb hE.measurableSet).limsup_eq.le

structure Both (u : U.states ω) (J : ProbabilityMeasure Graph) : Prop where
  fst : MeasurePreserving Prod.fst (J : Measure Graph) (volume.restrict (domain u.val.1.1 u.val.1.2))
  snd : MeasurePreserving Prod.snd (J : Measure Graph) (volume.restrict (domain u.val.1.1 u.val.1.2))

include A in
theorem both (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J)) : Both u J := by
  have ht := A.panel_limit hb
  have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hj continuous_fst
  have hs := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hj continuous_snd
  simp only [fun j ↦ (A.seen_marginals (b j) (k j)).1] at hf
  simp only [fun j ↦ (A.seen_marginals (b j) (k j)).2] at hs
  exact ⟨⟨measurable_fst,congrArg (fun ρ : ProbabilityMeasure Plane ↦ (ρ : Measure Plane))
    (tendsto_nhds_unique hf ht) |>.trans (A.sheet_eq u)⟩,
    ⟨measurable_snd,congrArg (fun ρ : ProbabilityMeasure Plane ↦ (ρ : Measure Plane))
    (tendsto_nhds_unique hs ht) |>.trans (A.sheet_eq u)⟩⟩

end Admitted
end PMix.Reversal.Atlas
