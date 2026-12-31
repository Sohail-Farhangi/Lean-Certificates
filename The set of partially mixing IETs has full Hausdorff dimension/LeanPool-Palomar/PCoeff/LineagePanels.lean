module

public import PCoeff.LineageSeparation
public import PMix.SeenPair
public import PMix.SeenPanel
public import PMix.SeenMarginals
public import PMix.SeenBoth

/-! # The planar weak limit has the two prescribed marginals -/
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



def squareProb : ProbabilityMeasure Plane := ⟨μ.prod μ,inferInstance⟩

def observe (U : Atlas n) (ω : ℕ → Fin U.m) (j k : ℕ) (p : Plane) : Graph :=
  ((U.stage ω j).scan p,(U.stage ω j).scan (toss U.docket (U.parameter ω) k p))

def seen (U : Atlas n) (ω : ℕ → Fin U.m) (j k : ℕ) :=
  squareProb.map (observe U ω j k)

def panel (U : Atlas n) (ω : ℕ → Fin U.m) (j : ℕ) :=
  squareProb.map (U.stage ω j).scan

include A in
theorem scan_mp (j : ℕ) :
    MeasurePreserving (U.stage ω j).scan (μ.prod μ)
      (volume.restrict (domain U.ch.row (U.wAt ω j) (U.rAt ω j))) :=
  (U.stage ω j).scan_area (U.normalized ω) (A.scale_pos j)

include A

theorem obs_mp (j k : ℕ) :
    MeasurePreserving (observe U ω j k) (μ.prod μ) (seen U ω j k) :=
  ⟨(A.scan_mp j).measurable.prodMk ((A.scan_mp j).measurable.comp
    (toss_mp (R₀:=U.docket) (U.normalized ω) k).measurable),rfl⟩

theorem panel_eq (j : ℕ) : (panel U ω j : Measure Plane) =
    volume.restrict (domain U.ch.row (U.wAt ω j) (U.rAt ω j)) := (A.scan_mp j).map_eq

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



def sheet (A : U.Admitted ω D δ) (u : U.states ω) : ProbabilityMeasure Plane :=
  ProbabilityMeasure.map (⟨(A.Frame u).area,A.probability u⟩ : ProbabilityMeasure (A.Frame u).Points) (A.Frame u).read

theorem sheet_eq (u : U.states ω) : (A.sheet u : Measure Plane) =
    volume.restrict (domain U.ch.row u.val.1.1 u.val.1.2) := by
  rw [← A.roof]
  exact (read_area (A.Frame u)).map_eq

theorem panel_mass (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    {E : Set Plane} (he : MeasurableSet E) :
    Tendsto (fun j ↦ (panel U ω (b j) : Measure Plane).real E)
      atTop (𝓝 ((A.sheet u : Measure Plane).real E)) := by
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.Frame u).w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 (A.Frame u).r) := by rw [A.roof]; exact hb.fst_nhds.snd_nhds
  simp only [A.panel_eq,A.sheet_eq,measureReal_def,Measure.restrict_apply he]
  refine area_limit (E := fun j ↦ E ∩ domain U.ch.row (U.wAt ω (b j)) (U.rAt ω (b j)))
    (S := E ∩ domain U.ch.row u.val.1.1 u.val.1.2) (M := volume) (Z := boxPlane δ) compact_plane.measurableSet
    compact_plane.measure_lt_top.ne (fun j ↦ he.inter (domain_meas U.ch.row _ _))
    (he.inter (domain_meas U.ch.row _ _)) (fun j ↦ inter_subset_right.trans (A.bounded_domain (b j))) ?_
  filter_upwards [generic_plane (A.Frame u).field 0] with p ⟨h,k⟩
  rw [add_zero] at k
  have hz : Tendsto (fun _ : ℕ ↦ p) atTop (𝓝 p) := tendsto_const_nhds
  filter_upwards [fixed_domain (A.Frame u) hw hr hz h k] with j hj
  rw [A.roof] at hj
  exact and_congr_right fun _ ↦ hj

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
theorem seen_marginals (j k : ℕ) :
    (seen U ω j k).map Prod.fst = panel U ω j ∧
    (seen U ω j k).map Prod.snd = panel U ω j := by
  have ho := A.obs_mp j k
  have ht := toss_mp (R₀:=U.docket) (U.normalized ω) k
  constructor
  · apply ProbabilityMeasure.toMeasure_injective
    change ((seen U ω j k : Measure Graph).map Prod.fst) = _
    rw [← ho.map_eq,Measure.map_map measurable_fst ho.measurable]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  change ((seen U ω j k : Measure Graph).map Prod.snd) = _
  rw [← ho.map_eq,Measure.map_map measurable_snd ho.measurable,A.panel_eq]
  exact ((A.scan_mp j).comp ht).map_eq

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

theorem panel_limit (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    Tendsto (fun j ↦ panel U ω (b j)) atTop (𝓝 (A.sheet u)) :=
  tendsto_of_forall_isClosed_limsup_real_le' fun _ hE ↦
    (A.panel_mass hb hE.measurableSet).limsup_eq.le

structure Both (u : U.states ω) (J : ProbabilityMeasure Graph) : Prop where
  fst : MeasurePreserving Prod.fst (J : Measure Graph) (volume.restrict (domain U.ch.row u.val.1.1 u.val.1.2))
  snd : MeasurePreserving Prod.snd (J : Measure Graph) (volume.restrict (domain U.ch.row u.val.1.1 u.val.1.2))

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
end PMix.Lineage.Atlas
end
