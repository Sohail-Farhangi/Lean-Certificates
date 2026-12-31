module

public import PCoeff.LineageCenter
public import PMix.DepthLower
public import PMix.DepthGap
public import PMix.DepthSweep
public import PMix.ChartAligned
public import PMix.DepthAlign
public import PMix.DepthCoupling

/-! # The coupling with the past and the increasing alignment events -/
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

def lowerPair (i : ℕ) := Prod.map (z.lower A i) (z.lower A i)
def lowerBoth (i : ℕ) := Prod.map (z.lowerPair A i) (id : Plane → Plane)

theorem lower_law (i : ℕ) :
    MeasurePreserving (z.lowerBoth A i) (z.law A 0) (z.law A i) := by
  induction i with
  | zero =>
    have he : z.lowerBoth A 0 = id := by
      funext q
      exact Prod.ext (Prod.ext (Route.unit (z.C A 0) q.1.1)
        (Route.unit (z.C A 0) q.1.2)) rfl
    rw [he]
    exact MeasurePreserving.id _
  | succ i ih =>
    have he : z.lowerBoth A (i+1) = Prod.map
        (Route.pairMap (z.C A (i+1)) (z.C A i) (z.step i)) (id : Plane → Plane) ∘
        z.lowerBoth A i := by
      funext q
      exact Prod.ext (Prod.ext (z.lower_succ A i q.1.1) (z.lower_succ A i q.1.2)) rfl
    rw [he]
    exact (z.step_law A i).comp ih

end Depth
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

def locate (i : ℕ) := (z.C A i).read ∘ z.lower A i

def gap (t : ℝ) (i : ℕ) (p : (z.C A 0).Points) : ℝ :=
  dist (z.locate A i p) (z.locate A i ((z.C A 0).V.move t p))

theorem mlocate (i : ℕ) : Measurable (z.locate A i) :=
  (z.C A i).read_meas.comp (z.lower_mp A i).measurable

theorem mgap (t : ℝ) (i : ℕ) : Measurable (z.gap A t i) :=
  (z.mlocate A i).dist ((z.mlocate A i).comp ((z.C A 0).vertical_meas t))

def memory := Prod.map (Prod.fst : (z.C A 0).Pair → (z.C A 0).Points) (id : Plane → Plane)

theorem mmemory : Measurable (z.memory A) := measurable_fst.prodMap measurable_id

theorem prob_law (i : ℕ) : IsProbabilityMeasure (z.law A i) := by
  change IsProbabilityMeasure (A.joint (z.state i) (z.frameAt i).2)
  constructor
  rw [← (A.joint_mp _ _).measure_preimage MeasurableSet.univ.nullMeasurableSet,
    preimage_univ,measure_univ]

variable {A z} {ρ : CouplingSpace} {t : ℝ}

theorem Centered.source (h : z.Centered A t ρ) :
    MeasurePreserving (Prod.fst ∘ z.memory A) (z.law A 0) (z.C A 0).area := by
  have hp := A.joint_first (z.state 0) (z.frameAt 0).2
  refine ⟨measurable_fst.comp (z.mmemory A),?_⟩
  change (z.law A 0).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst]
  unfold law
  rw [hp.map_eq,← h.graph.map_eq,Measure.map_map measurable_fst h.graph.measurable]
  exact Measure.map_id

end Depth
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

open PMix.Isolation
variable {t L ε k R a : ℝ} {i j : ℕ}

def sweep (i : ℕ) (s : ℝ) : (z.C A 0).Points → (z.C A 0).Points :=
  (z.C A 0).V.move (z.scale i * s)

theorem scale_meas {Y : Type*} [MeasurableSpace Y] (T : ℝ → Y → Y)
    (hm : Measurable (fun q : Y × ℝ ↦ T q.2 q.1)) (c : ℝ) :
    Measurable (fun q : Y × ℝ ↦ T (c*q.2) q.1) :=
  hm.comp (show Measurable (fun q : Y × ℝ ↦ (q.1,c*q.2))
      from measurable_fst.prodMk (measurable_const.mul measurable_snd))

theorem msweep (i : ℕ) :
    Measurable (fun q : (z.C A 0).Points × ℝ ↦ z.sweep A i q.2 q.1) :=
  scale_meas (fun t ↦ ⇑((z.C A 0).V.move t)) (z.C A 0).vertical_joint (z.scale i)

theorem sweep_mp (i : ℕ) (s : ℝ) :
    MeasurePreserving (z.sweep A i s) (z.C A 0).area (z.C A 0).area :=
  (z.C A 0).v_area _

theorem sweep_tends (p : (z.C A 0).Points) (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun i ↦ (z.C A 0).read (z.sweep A i s p)) atTop (𝓝 ((z.C A 0).read p)) := by
  rcases hs.eq_or_lt with rfl | h
  · simp [sweep,(z.C A 0).V.zero]
  have hf := (z.scale_limit A).mul_const s
  rw [zero_mul] at hf
  have ht := (z.C A 0).read_right p (fun i ↦ mul_pos (z.down A i).pos h) hf
  rw [(z.C A 0).V.zero] at ht
  exact ht

theorem sweep_spill {Q : Set (z.C A 0).Points} (hq : MeasurableSet Q)
    (hl : 0 < L) (he : 0 < ε) :
    ∀ᶠ i in atTop, ((z.C A 0).area.prod volume).real (spill (z.sweep A i) Q L) < ε := by
  have : IsProbabilityMeasure (z.C A 0).area := A.probability _
  exact spill_small (z.msweep A) (z.sweep_mp A) (z.C A 0).embed (z.sweep_tends A) hq hl he

end Depth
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



def aligned (u : U.states ω) (t : ℝ) : Set (A.Frame u).Points :=
  {a | (A.Frame u).label ((A.Frame u).V.move t a) = (A.Frame u).label a ∧
    (A.Frame u).ht ((A.Frame u).V.move t a) = (A.Frame u).ht a}

theorem maligned (u : U.states ω) (t : ℝ) : MeasurableSet (A.aligned u t) :=
  (measurableSet_eq_fun ((A.Frame u).mlabel.comp ((A.Frame u).vertical_meas t))
    (A.Frame u).mlabel).inter (measurableSet_eq_fun
    ((A.Frame u).mht.comp ((A.Frame u).vertical_meas t)) (A.Frame u).mht)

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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

def agreeAt (t : ℝ) (i : ℕ) :=
  z.lower A i ⁻¹' A.aligned (z.state i) ((z.scale i)⁻¹*t)

def agree (t : ℝ) := ⋃ i, z.agreeAt A t i

theorem agree_meas (t : ℝ) (i : ℕ) : MeasurableSet (z.agreeAt A t i) :=
  (A.maligned _ _).preimage (z.lower_mp A i).measurable

theorem magree (t : ℝ) : MeasurableSet (z.agree A t) := MeasurableSet.iUnion (z.agree_meas A t)

theorem agree_iff (t : ℝ) (i : ℕ) (p : (z.C A 0).Points) :
    p ∈ z.agreeAt A t i ↔
    (z.C A i).label (z.lower A i ((z.C A 0).V.move t p)) = (z.C A i).label (z.lower A i p) ∧
    (z.C A i).ht (z.lower A i ((z.C A 0).V.move t p)) = (z.C A i).ht (z.lower A i p) := by
  rw [lower,Route.unwrap,(z.down A i).vertical]
  rfl

theorem agree_mono (t : ℝ) : Monotone (z.agreeAt A t) := by
  apply monotone_nat_of_le_succ
  intro i p hp
  rw [z.agree_iff A] at hp ⊢
  rw [z.lower_succ A,z.lower_succ A]
  have h := (z.returns A i).synchronized (z.C A (i+1)) (z.C A i) hp.1 hp.2
  exact ⟨h.1,h.2.1⟩

end Depth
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

variable {A z} {ρ : CouplingSpace} {t : ℝ}

def Centered.coupling (h : z.Centered A t ρ) :
    PastCoupling (z.C A 0).area ρ (z.gap A t) where
  θ := ProbabilityMeasure.map (⟨_,z.prob_law A 0⟩ : ProbabilityMeasure ((z.C A 0).Pair × Plane)) (z.memory A)
  src := by
    refine ⟨measurable_fst,?_⟩
    change ((z.law A 0).map (z.memory A)).map Prod.fst = _
    rw [Measure.map_map measurable_fst (z.mmemory A),h.source.map_eq]
  old := by
    refine ⟨measurable_snd,?_⟩
    change ((z.law A 0).map (z.memory A)).map Prod.snd = _
    rw [Measure.map_map measurable_snd (z.mmemory A),← h.old]
    exact (A.joint_old (z.state 0) (z.frameAt 0).2).map_eq
  measurable := z.mgap A t

theorem Centered.ae_graph (h : z.Centered A t ρ) :
    ∀ᵐ p ∂z.law A 0, p.1.2 = (z.C A 0).V.move t p.1.1 := by
  have : MeasurableEq (z.C A 0).Points := by have := (z.C A 0).std; infer_instance
  have hp : ∀ᵐ q ∂A.intrinsic (z.state 0) ((z.frameAt 0).2.map Prod.fst),
      q.2 = (z.C A 0).V.move t q.1 := by
    rw [← h.graph.map_eq]
    exact (ae_map_iff h.graph.measurable.aemeasurable
      (measurableSet_eq_fun measurable_snd (((z.C A 0).vertical_meas t).comp measurable_fst))).mpr
        (.of_forall fun _ ↦ rfl)
  exact (A.joint_first _ _).quasiMeasurePreserving.ae hp

end Depth
end PMix.Lineage.Atlas
end
