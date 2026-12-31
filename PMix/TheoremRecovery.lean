module

public import PMix.DepthPositive
public import PMix.FavorableComparison

/-! # Reduction to spectral recovery on a single geometrically good picture -/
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

variable {z w : U.Tape} {b k : ℕ → ℕ} {ρ : CouplingSpace}

open Depth

def Admitted.Recovery : Prop :=
  ∀ u : U.states ω, ∀ J : ProbabilityMeasure Picture,
    A.Splits u (J.map Prod.fst) →
    (∃ b k : ℕ → ℕ, Tendsto b atTop atTop ∧ Tendsto k atTop atTop ∧
      Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val) ∧
      Tendsto (fun j ↦ recordLaw U ω (b j) (k j)) atTop (𝓝 J)) →
    OffProduct J

theorem Admitted.product_of_recovery (hr : A.Recovery) :
    ProductComparison (exchange (evenOrder n) (U.family.parameter ω)) := by
  intro ρ hρ
  obtain ⟨z,t,h⟩ := choose_center A hρ
  obtain ⟨w,hw,u,hu,hs⟩ := A.extract_good z.property
  have hc : OffProduct (w 0).2 := by
    obtain ⟨b,k,hb,hk,ht,_⟩ := realize_adjacent (actual_shadow z.property hw)
    apply hr u _ hs
    refine ⟨b,k,hb,hk,?_,ht.snd_nhds⟩
    rw [hu]
    exact ht.fst_nhds
  have hdom := hc.le
  rw [h.old_law hw] at hdom
  have hT := exchange_preserves (evenOrder n) (U.family.normalized ω)
  have hprod := hρ.prod_ergodic hdom (h.nontrivial hw) hT
  have : IsProbabilityMeasure (z.C A 0).area := A.probability _
  exact ⟨singularMass ρ,h.coupling.attains_singular (h.recovers hw hc.off_null)
    (z.magree A t) (z.persistent A t) (z.agree_attained A h.pos),
    (le_add_of_nonneg_right (Measure.zero_le _)).trans_eq (hρ.decomposition hT hprod)⟩

theorem theoremA_of_recovery
    (hr : ∀ {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ}
      {D : Settings U.family.A} (A : U.Admitted ω D δ), A.Recovery) : TheoremA :=
  theoremA_of_favorable fun _ hn he _ hf _ _ _ hreg ↦
    Admitted.product_of_recovery _ (hr ⟨hn,he,hf,hreg⟩)

end PMix.Reversal.Atlas
