module

public import PCoeff.LineageObserve
public import PCoeff.LineageSeparation
public import PCoeff.LineageReelDecomposition
public import PMix.ProbePath
public import PMix.ProbeGap
public import PMix.ProbeRecording
public import PMix.ProbeFirm
public import PMix.OrbitFirm

/-! # Quantitative separation for all measurable events on the limiting components -/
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

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


variable {ν : P.Law A} {b e : ℝ}

def IsolatedAt (j : ℕ) (ν : Measure (P.rows A j).Pair) (b e : ℝ) :=
  ∀ F : Set (P.rows A j).Points, MeasurableSet F → (P.rows A j).Layer F →
    ∀ t : ℝ, 0 ≤ t → e < (P.rows A j).area.real ((P.rows A j).fault F t) →
    b < ν.real ((P.rows A j).clash F)

theorem pulled_gap (h : P.Transport A ν) (ha : ∀ j, P.IsolatedAt A j (ν j) b e)
    (j : ℕ) {F : Set (P.rows A 0).Points} (hm : MeasurableSet F)
    (hf : (P.rows A j).Layer (Route.unwrap (P.rows A 0) (P.rows A j) (P.scale j) ⁻¹' F))
    {t : ℝ} (ht : 0 ≤ t) (hw : e < (P.rows A 0).area.real ((P.rows A 0).fault F t)) :
    b < (ν 0).real ((P.rows A 0).clash F) := by
  rw [← (P.initial A h j).measureReal_preimage ((P.rows A 0).clash_meas hm).nullMeasurableSet]
  have hp := (P.from_start A j).pos
  apply ha j _ (hm.preimage (Route.measurable)) hf (P.scale j*t) (mul_nonneg hp.le ht)
  rw [(P.from_start A j).fault_mass _ _ _ hm,inv_mul_cancel_left₀ hp.ne']
  exact hw

end Path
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

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


variable {ν : P.Law A} {b e : ℝ}

theorem strong_gap (hb : 0 < b) (he : 0 < e)
    (h : P.Transport A ν) (hj : A.Joining (P.pt 0) (ν 0))
    (ha : ∀ j, P.IsolatedAt A j (ν j) b e)
    {E : Set (P.rows A 0).Points} (hm : MeasurableSet E)
    {t : ℝ} (ht : 0 ≤ t) (hw : 2*e < (P.rows A 0).area.real ((P.rows A 0).fault E t)) :
    b/2 < (ν 0).real ((P.rows A 0).clash E) := by
  let C := P.rows A 0
  have : IsProbabilityMeasure C.area := A.probability _
  have : IsProbabilityMeasure (ν 0) := hj.prob
  obtain ⟨V,hV,hf⟩ := P.obs_near A hm (show 0 < min b e / 8 by positivity)
  obtain ⟨j,h₁,h₂⟩ := hf.exists
  let F := P.observation A j ⁻¹' V
  have hF : MeasurableSet F := hV.preimage (P.obs_meas A j)
  have hi : MeasurePreserving id C.area C.area := MeasurePreserving.id _
  have ha' : C.area.real (C.fault E t) ≤ C.area.real (C.fault F t) +
      2*(C.area.real (E \ F) + C.area.real (F \ E)) := compare_clash hi (C.v_area t) hm hF
  have hf' : e < C.area.real (C.fault F t) := by
    linarith only [ha',hw,h₁,h₂,min_le_right b e,he]
  have hg := P.pulled_gap A h ha j hF (P.obs_layer A j V) ht hf'
  have h₃ : MeasurePreserving Prod.fst (ν 0) C.area := ⟨measurable_fst,hj.first⟩
  have h₄ : MeasurePreserving Prod.snd (ν 0) C.area := ⟨measurable_snd,hj.second⟩
  have hk : (ν 0).real (C.clash F) ≤ (ν 0).real (C.clash E) +
      2*(C.area.real (F \ E) + C.area.real (E \ F)) := compare_clash h₃ h₄ hF hm
  linarith only [hk,hg,h₁,h₂,min_le_left b e]

end Path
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
variable {g : X → U.states ω} {p : X → Graph}

variable [StandardBorelSpace X] [Nonempty X] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}
    {I : Type*} {T : I → X → X} {R : ℤ → X → X}
    (H : Components.Frame μ T w R) [Countable I] [MeasurableEq Y]


def FirmAt (u : U.states ω) (ν : Measure (A.Frame u).Pair) (e b : ℝ) :=
  A.Joining u ν ∧ ((∀ᵐ q ∂ν, q.1 = q.2) ∨
    ∀ E : Set (A.Frame u).Points, MeasurableSet E → ∀ t : ℝ, 0 ≤ t →
      e < (A.Frame u).area.real ((A.Frame u).fault E t) →
      b < ν.real ((A.Frame u).clash E))

theorem firmAt_recording {τ : I → X → ℝ} (L : A.Recording μ w R T g p τ)
    {e : ℝ} (he : 0 < e) :
    ∃ b > 0, ∀ᵐ x ∂μ, A.FirmAt (g x) (A.sampled g p H.kernel x) e b := by
  obtain ⟨d,hd,hl⟩ := A.limit_motion (half_pos he)
  obtain ⟨b,hb,h⟩ := A.isolated_recording H L hd
  have ht := A.stack_law H L.obs L.freeze L.link L.stack
  have hr := ae_all_iff.mpr fun i : ℕ ↦ ((H.levels 1).iterate i).quasiMeasurePreserving.ae
    (L.link.and (h.and ht))
  refine ⟨b/2,half_pos hb,?_⟩
  filter_upwards [hr] with x hh
  let P : U.Path ω := ⟨fun i ↦ g ((R 1)^[i] x),fun i ↦ by
    rw [Function.iterate_succ_apply']
    exact (hh i).1⟩
  let ρ := A.sampled g p H.kernel
  let J : P.Law A := fun j ↦ ρ ((R 1)^[j] x)
  have ht' : P.Transport A J := by
    intro i
    let F (y : X) := MeasurePreserving (Route.pairMap (A.Frame (g ((R 1)^[i] x)))
      (A.Frame (g y)) (g ((R 1)^[i] x)).val.2.1) (ρ y) (ρ ((R 1)^[i] x))
    change F ((R 1)^[i+1] x)
    rw [Function.iterate_succ_apply']
    exact (hh i).2.2
  have hj : A.Joining (P.pt 0) (J 0) := (hh 0).2.1.1
  refine ⟨hj,or_iff_not_imp_left.mpr ?_⟩
  intro hn E hm t ht₀ hw
  have ha (j : ℕ) : P.IsolatedAt A j (J j) b (e/2) := by
    intro F hF hfl s hs hw'
    rcases (hh j).2.1.2 with hdiag | hgap
    · exfalso
      apply hn
      change ∀ᵐ q ∂J 0, q.1 = q.2
      rw [← (P.initial A ht' j).map_eq]
      have := (P.rows A 0).std
      have : MeasurableEq (P.rows A 0).Points := inferInstance
      refine (ae_map_iff (P.initial A ht' j).measurable.aemeasurable
        (measurableSet_eq_fun measurable_fst measurable_snd)).mpr ?_
      filter_upwards [hdiag] with q hq
      exact congrArg (Route.unwrap (P.rows A 0) (P.rows A j) (P.scale j)) hq
    exact hgap _ hF hfl (hl _ _ hF hfl s hs hw')
  exact P.strong_gap A hb (half_pos he) ht' hj ha hm ht₀ (by rwa [show 2*(e/2)=e by ring])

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
variable {g : X → U.states ω} {p : X → Graph}

variable [StandardBorelSpace X] [Nonempty X] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}
    {I : Type*} {T : I → X → X} {R : ℤ → X → X}
    (H : Components.Frame μ T w R) [Countable I] [MeasurableEq Y]


def Firm (u : U.states ω) (ν : Measure (A.Frame u).Pair) :=
  A.Joining u ν ∧ ((∀ᵐ q ∂ν, q.1 = q.2) ∨
    ∀ e : ℝ, 0 < e → ∃ b > 0,
      ∀ E : Set (A.Frame u).Points, MeasurableSet E → ∀ t : ℝ, 0 ≤ t →
      e < (A.Frame u).area.real ((A.Frame u).fault E t) →
      b < ν.real ((A.Frame u).clash E))

theorem firm_recording {τ : I → X → ℝ} (L : A.Recording μ w R T g p τ) :
    ∀ᵐ x ∂μ, A.Firm (g x) (A.sampled g p H.kernel x) := by
  let a : ℕ → ℝ := fun j ↦ 1/((j:ℝ)+1)
  have ha (j : ℕ) : 0 < a j := by unfold a; positivity
  choose b hb h using fun j ↦ A.firmAt_recording H L (ha j)
  filter_upwards [ae_all_iff.mpr h] with x hx
  refine ⟨(hx 0).1,or_iff_not_imp_left.mpr ?_⟩
  intro hn e he
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds he)).exists
  exact ⟨b j,hb j,fun E hm t ht hw ↦ (Or.resolve_left (hx j).2 hn) E hm t ht (hj.trans hw)⟩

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



theorem Firm.separated {ν : Measure (A.Frame u).Pair} (h : A.Firm u ν)
    (hn : ¬ (∀ᵐ q ∂ν, q.1 = q.2)) : Twist.Separated (A.Frame u).area ν := by
  let C := A.Frame u
  have : IsProbabilityMeasure C.area := A.probability _
  have he : ErgodicLaw (fun t ↦ ⇑(C.V.move t)) C.area := by
    change ErgodicLaw _ (A.Frame u).area
    rw [← h.1.first]
    exact push_ergodic (V:=fun t ↦ ⇑(C.V.together.move t)) measurable_fst h.1.erg
      (fun t ↦ ⟨t,.of_forall fun _ ↦ rfl⟩)
  exact Twist.separate (T:=C.V) C.v_area he (h.2.resolve_left hn)

end Admitted
end PMix.Lineage.Atlas
end
