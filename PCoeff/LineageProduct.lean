module

public import PCoeff.LineageLaw
public import PMix.OffStationary
public import PMix.OffIntegral
public import PMix.OffFactor
public import PMix.OffUniform

/-! # Product structure of the old coordinates away from the diagonal -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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

open PMix.Lineage.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

open Depth Screen


theorem old_clean (v : A.SpectralView A.chain.channels u L b k π) :
    ∀ᵐ p ∂(L.map Prod.snd : Measure Plane), ContinuousAt (oldShift U ω) p := by
  have h := A.old_marginals v
  have hf : MeasurePreserving Prod.fst (L.map Prod.snd : Measure Plane) μ :=
    ⟨measurable_fst,congrArg ProbabilityMeasure.toMeasure h.1⟩
  have hs : MeasurePreserving Prod.snd (L.map Prod.snd : Measure Plane) μ :=
    ⟨measurable_snd,congrArg ProbabilityMeasure.toMeasure h.2⟩
  have he := exchange_clean U.docket.π (U.docket.norm (U.normalized ω))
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
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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

open PMix.Lineage.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

open Depth Screen


theorem integral_off {g : Plane → ℝ} (hm : Measurable g) :
    (∫ z, apartWeight z.1 * g z.2 ∂(L : Measure Picture)) =
      ∫ p, g p ∂offLaw L := by
  unfold offLaw
  rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
    ← integral_indicator mapart]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z.1.1 ≠ z.1.2 <;> simp [apartWeight,Set.indicator,apart,hz]

theorem gap_off (he : MeasurableSet E) (hb : MeasurableSet B) (hb' : MeasurableSet B') :
    (∫ z, apartWeight z.1 * gapTest E B B' z.2 ∂(L : Measure Picture)) =
      (offLaw L).real (E ×ˢ B) - (offLaw L).real (E ×ˢ B') := by
  rw [integral_off (mgapTest he hb hb')]
  have hh : gapTest E B B' = fun p : Plane ↦
      (E ×ˢ B).indicator (fun _ ↦ (1:ℝ)) p -
      (E ×ˢ B').indicator (fun _ ↦ (1:ℝ)) p := by
    funext p
    by_cases h : p.1 ∈ E <;> simp [gapTest,flag,indicator,h]
  rw [hh,integral_sub ((integrable_const _).indicator (he.prod hb))
    ((integrable_const _).indicator (he.prod hb'))]
  exact congrArg₂ (· - ·) (integral_indicator_one (he.prod hb)) (integral_indicator_one (he.prod hb'))

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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

open PMix.Lineage.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

open Depth Screen


theorem off_rect (v : A.SpectralView A.chain.channels u L b k π) :
    A.chain.RectBalance (offLaw L) := by
  intro q I a ha s J r hr
  have h := apart_zero A v ha hr
  rw [gap_off ((U.stage ω q).floor_meas ha)
    ((U.stage ω s).floor_meas (Nat.lt_of_succ_lt hr))
    ((U.stage ω s).floor_meas hr),sub_eq_zero] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

theorem off_factor (v : A.SpectralView A.chain.channels u L b k π) :
    offLaw L = ((offLaw L).map Prod.fst).prod μ :=
  A.chain.factorization (A.off_fst v) (A.off_snd v) (A.off_rect v)

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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

open PMix.Lineage.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

open Depth Screen


theorem off_raw (L : ProbabilityMeasure Picture) (he : MeasurableSet E) :
    (offLaw L).map Prod.fst E =
      (L : Measure Picture) ((Prod.snd ⁻¹' (Prod.fst ⁻¹' E)) ∩ apart) := by
  unfold offLaw
  rw [Measure.map_apply measurable_fst he,
    Measure.map_apply measurable_snd (he.preimage measurable_fst),
    Measure.restrict_apply ((he.preimage measurable_fst).preimage measurable_snd)]

theorem off_preserves (v : A.SpectralView A.chain.channels u L b k π) :
    MeasurePreserving (exchange U.docket.π (U.docket.strip (U.parameter ω)))
      ((offLaw L).map Prod.fst) ((offLaw L).map Prod.fst) := by
  have ht := (exchange_preserves U.docket.π (U.docket.norm (U.normalized ω))).measurable
  refine ⟨ht,?_⟩
  ext E he
  rw [Measure.map_apply ht he,off_raw L (he.preimage ht),off_raw L he]
  exact (A.old_invariant v).measure_preimage
    (((he.preimage measurable_fst).preimage measurable_snd).inter mapart).nullMeasurableSet

theorem off_uniform (v : A.SpectralView A.chain.channels u L b k π) :
    (offLaw L).map Prod.fst = (L : Measure Picture) apart • μ := by
  obtain ⟨c,hc⟩ := A.chain.ergodic.eq_smul_of_absolutelyContinuous
    (A.off_preserves v) (A.off_fst v)
  have hm := off_raw L MeasurableSet.univ
  rw [hc] at hm
  simp only [preimage_univ,univ_inter,Measure.smul_apply,smul_eq_mul,
    measure_univ,mul_one] at hm
  rw [hc,hm]

end Admitted
end PMix.Lineage.Atlas
end
