module

public import PCoeff.LineagePanels
public import PMix.SeenApproach
public import PMix.SeenRecord
public import PMix.SeenOld
public import PMix.SeenToss
public import PMix.SeenMarch

/-! # The original graph law recorded jointly with the scan -/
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



theorem approach (ht : 0 ≤ t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    ∀ᵐ p ∂volume.restrict (domain U.ch.row u.val.1.1 u.val.1.2),
      Weak.Approaches (translate U ω t ∘ b) (A.flow u t) p := by
  filter_upwards [ae_restrict_mem (domain_meas U.ch.row _ _),
    ae_restrict_of_ae (generic_plane (A.Frame u).field t),
    ae_restrict_of_ae (generic_plane (A.Frame u).field 0)] with p hp hh hz
  have hy : 0 ≤ p.2 := by obtain ⟨_,_,h⟩ := hp; exact h.1
  have h0 : 0 < p.2 := hy.lt_of_ne fun he ↦ hz.2 (by rw [← he,add_zero]; exact
    (A.Frame u).field.zero_mem)
  rw [← A.roof] at hp
  apply Weak.by_seq
  intro a ha z h
  exact (A.flow_limit (b := b ∘ a) ht (hbig.comp ha) (hb.comp ha) h hp hh.1 hh.2
    (h.snd_nhds.eventually (Ici_mem_nhds h0))).2.2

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



variable {k : ℕ → ℕ} {J : ProbabilityMeasure Graph}


abbrev Picture := Graph × Plane

def recordAt (U : Atlas n) (ω : ℕ → Fin U.m) (j k : ℕ) (p : Plane) : Picture :=
  (observe U ω j k p,(p.1,climb U.docket (U.parameter ω) k p.1))

def recordLaw (U : Atlas n) (ω : ℕ → Fin U.m) (j k : ℕ) : ProbabilityMeasure Picture :=
  squareProb.map (recordAt U ω j k)

include A in
theorem record_mp (j k : ℕ) :
    MeasurePreserving (recordAt U ω j k) (μ.prod μ) (recordLaw U ω j k) :=
  ⟨(A.obs_mp j k).measurable.prodMk
    ((graph_measurable (exchange_preserves U.docket.π (U.docket.norm (U.normalized ω))).measurable k).comp
      measurable_fst),rfl⟩

include A in
theorem record_first (j k : ℕ) : (recordLaw U ω j k).map Prod.fst = seen U ω j k := by
  apply ProbabilityMeasure.toMeasure_injective
  change (recordLaw U ω j k : Measure Picture).map Prod.fst = _
  rw [← (A.record_mp j k).map_eq,Measure.map_map measurable_fst (A.record_mp j k).measurable]
  rfl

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



variable {k : ℕ → ℕ} {J : ProbabilityMeasure Graph}


include A in
theorem record_old (j k : ℕ) : (recordLaw U ω j k).map Prod.snd =
    graph (exchange U.docket.π (U.docket.strip (U.parameter ω))) k := by
  apply ProbabilityMeasure.toMeasure_injective
  change (recordLaw U ω j k : Measure Picture).map Prod.snd = _
  rw [← (A.record_mp j k).map_eq,Measure.map_map measurable_snd (A.record_mp j k).measurable]
  let T := exchange U.docket.π (U.docket.strip (U.parameter ω))
  have ht : Measurable T := (exchange_preserves U.docket.π (U.docket.norm (U.normalized ω))).measurable
  change (μ.prod μ).map ((fun x ↦ (x,T^[k] x)) ∘ Prod.fst) = _
  rw [← Measure.map_map (graph_measurable ht k) measurable_fst,
    (show MeasurePreserving Prod.fst (μ.prod μ) μ from measurePreserving_fst).map_eq]
  rfl

variable {P : ProbabilityMeasure Picture} {ρ : CouplingSpace}

include A in
theorem picture_limit (hp : Tendsto (fun j ↦ recordLaw U ω (b j) (k j)) atTop (𝓝 P)) :
    Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 (P.map Prod.fst)) := by
  have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp continuous_fst
  simpa only [A.record_first] using hf

include A in
theorem old_limit (hp : Tendsto (fun j ↦ recordLaw U ω (b j) (k j)) atTop (𝓝 P))
    (ht : Tendsto (fun j ↦ graph (exchange U.docket.π (U.docket.strip (U.parameter ω))) (k j))
      atTop (𝓝 ρ)) : P.map Prod.snd = ρ := by
  have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp continuous_snd
  simp only [A.record_old] at hf
  exact tendsto_nhds_unique hf ht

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



theorem toss_comm (U : Atlas n) (x : Row (n+2)) (a b : ℕ) (p : Plane) :
    toss U.docket x a (toss U.docket x b p) = toss U.docket x b (toss U.docket x a p) := by
  apply Prod.ext
  · change (exchange U.docket.π (U.docket.strip x))^[a] ((exchange U.docket.π (U.docket.strip x))^[b] p.1) =
      (exchange U.docket.π (U.docket.strip x))^[b] ((exchange U.docket.π (U.docket.strip x))^[a] p.1)
    rw [← Function.iterate_add_apply,add_comm a b,Function.iterate_add_apply]
  rfl

def march (U : Atlas n) (ω : ℕ → Fin U.m) (t : ℝ) (j : ℕ) :=
  Prod.map (translate U ω t j) (translate U ω t j)

include A in
theorem step_scan (j : ℕ) (t : ℝ) (hp : p ∈ squareUnit) :
    translate U ω t j ((U.stage ω j).scan p) =
      (U.stage ω j).scan (toss U.docket (U.parameter ω) (delay U ω t j) p) := by
  unfold translate scaleAt roofAt
  rw [(U.stage ω j).source_scan (U.normalized ω) (A.scale_pos j) hp]

include A in
theorem step_observe (j k : ℕ) (t : ℝ) :
    march U ω t j ∘ observe U ω j k =ᵐ[μ.prod μ]
      observe U ω j k ∘ toss U.docket (U.parameter ω) (delay U ω t j) := by
  filter_upwards [square_full,(toss_mp (R₀:=U.docket) (U.normalized ω) k).quasiMeasurePreserving.ae
    square_full] with p hp hk
  simp only [Function.comp_apply,march,observe,Prod.map_apply,A.step_scan _ _ hp,
    A.step_scan _ _ hk,toss_comm U (U.parameter ω) k (delay U ω t j)]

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



include A in
theorem march_preserves (j k : ℕ) (t : ℝ) :
    MeasurePreserving (march U ω t j) (seen U ω j k) (seen U ω j k) := by
  have hm := A.translate_meas t j
  have hf : Measurable (march U ω t j) := hm.prodMap hm
  have ho := A.obs_mp j k
  have ht := toss_mp (R₀:=U.docket) (U.normalized ω) (delay U ω t j)
  refine ⟨hf,?_⟩
  conv_lhs => rw [← ho.map_eq,Measure.map_map hf ho.measurable,
    Measure.map_congr (A.step_observe j k t)]
  exact (ho.comp ht).map_eq

def motion (u : U.states ω) (t : ℝ) := Prod.map (A.flow u t) (A.flow u t)

theorem motion_meas (u : U.states ω) (t : ℝ) : Measurable (A.motion u t) :=
  (A.flow_meas u t).prodMap (A.flow_meas u t)

end Admitted
end PMix.Lineage.Atlas
end
