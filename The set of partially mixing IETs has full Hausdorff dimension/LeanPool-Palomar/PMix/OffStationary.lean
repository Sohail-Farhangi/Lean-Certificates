module

public import PMix.OffApproach
public import PMix.OffClean

/-! # A limiting observation is stationary in the old coordinates alone -/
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

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Reversal.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

open Depth Screen


theorem old_clean (v : A.SpectralView A.chain.channels u L b k π) :
    ∀ᵐ p ∂(L.map Prod.snd : Measure Plane), ContinuousAt (oldShift U ω) p := by
  have h := A.old_marginals v
  have hf : MeasurePreserving Prod.fst (L.map Prod.snd : Measure Plane) μ :=
    ⟨measurable_fst,congrArg ProbabilityMeasure.toMeasure h.1⟩
  have hs : MeasurePreserving Prod.snd (L.map Prod.snd : Measure Plane) μ :=
    ⟨measurable_snd,congrArg ProbabilityMeasure.toMeasure h.2⟩
  have he := exchange_clean (evenOrder n) (U.family.normalized ω)
  filter_upwards [hf.quasiMeasurePreserving.ae he,hs.quasiMeasurePreserving.ae he]
    with p hx hy
  exact (hx.comp continuousAt_fst).prodMk (hy.comp continuousAt_snd)

theorem old_invariant (v : A.SpectralView A.chain.channels u L b k π) :
    MeasurePreserving (Prod.map (id : Graph → Graph) (oldShift U ω)) L L := by
  refine Weak.invariant (T := shiftAt U ω ∘ b) v.law
    (fun j ↦ A.unit_preserves (b j) (k j)) (measurable_id.prodMap (old_mshift U ω)) ?_
  have hf : MeasurePreserving Prod.fst (L : Measure Picture) (L.map Prod.fst : Measure Graph) :=
    ⟨measurable_fst,rfl⟩
  have hs : MeasurePreserving Prod.snd (L : Measure Picture) (L.map Prod.snd : Measure Plane) :=
    ⟨measurable_snd,rfl⟩
  filter_upwards [hf.quasiMeasurePreserving.ae (A.geom_approach v),
    hs.quasiMeasurePreserving.ae (A.old_clean v)] with z hg hc
  apply Weak.by_seq
  intro a ha w hw
  exact (hg.comp (ha.prodMk hw.fst_nhds)).prodMk_nhds (hc.tendsto.comp hw.snd_nhds)

end Admitted
end PMix.Reversal.Atlas
