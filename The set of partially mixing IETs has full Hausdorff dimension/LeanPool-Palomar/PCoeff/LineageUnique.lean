module

public import PCoeff.LineageDecay
public import PMix.SlideObservations
public import PMix.SlideFull
public import PMix.SlideProbability
public import PMix.SlideMarginal

/-! # Uniqueness of vertical measure and identification of marginals -/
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
namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)


def observation (j : ℕ) : (P.rows A 0).Points → ℝ × ℝ :=
  (P.rows A 0).read ∘ Route.unwrap (P.rows A 0) (P.rows A j) (P.scale j) ∘
    (P.rows A j).mark ∘ ((P.from_start A j).invert (P.rows A 0) (P.rows A j)).symm

theorem obs_meas (j : ℕ) : Measurable (P.observation A j) :=
  (P.rows A 0).read_meas.comp ((Route.measurable (B:=P.rows A 0) (T:=P.rows A j) (c:=P.scale j) (h:=(P.scale j)⁻¹)).comp ((P.rows A j).mark_meas.comp
    ((P.from_start A j).invert (P.rows A 0) (P.rows A j)).symm.measurable))

theorem obs_tends (p : (P.rows A 0).Points) :
    Tendsto (fun j ↦ P.observation A j p) atTop (𝓝 ((P.rows A 0).read p)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun i ↦ dist_nonneg) (f := fun j ↦
    dist (P.observation A j p) ((P.rows A 0).read p))
    (g := fun j ↦ P.scale j * δ⁻¹) (fun j ↦ ?_) ?_
  · let E := (P.from_start A j).invert (P.rows A 0) (P.rows A j)
    have hh := (P.from_start A j).mark_dist (P.rows A 0) (P.rows A j)
      (b := δ⁻¹) (A.bounds (P.pt j)).1.1.2 (E.symm p)
    have he : Route.unwrap (P.rows A 0) (P.rows A j) (P.scale j) (E.symm p) = p :=
      E.apply_symm_apply p
    rw [he] at hh
    exact hh
  · simpa using (P.tends A).mul_const δ⁻¹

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
namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)


variable {ν σ : Measure (P.rows A 0).Points} [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]

theorem obs_same (hv : (P.rows A 0).Invariant ν) (hs : (P.rows A 0).Invariant σ)
    (j : ℕ) : ν.map (P.observation A j) = σ.map (P.observation A j) := by
  let F := P.from_start A j
  let C := P.rows A 0
  let R := P.rows A j
  let E := F.invert C R
  ext s hm
  let Z := Route.unwrap C R (P.scale j) ⁻¹' (C.read ⁻¹' s)
  have hz : MeasurableSet Z := (hm.preimage C.read_meas).preimage (Route.measurable)
  have ht := hz.preimage R.mark_meas
  have hh := P.layer_eq A (j := j) (F.transport C R hv) (F.transport C R hs)
    ht (R.mark_layer Z)
  rw [Measure.map_apply E.symm.measurable ht,Measure.map_apply E.symm.measurable ht] at hh
  rw [Measure.map_apply (P.obs_meas A j) hm,Measure.map_apply (P.obs_meas A j) hm]
  exact hh

theorem vertical_unique (hv : (P.rows A 0).Invariant ν) (hs : (P.rows A 0).Invariant σ) :
    ν = σ := by
  have hh := map_limit (P.obs_meas A) (P.rows A 0).read_meas (P.obs_tends A) (P.obs_same A hv hs)
  ext s hm
  let C := P.rows A 0
  have ht := C.embed.measurableSet_image.mpr hm
  have he := congrArg (fun ρ ↦ ρ (C.read '' s)) hh
  change ν.map C.read (C.read '' s) = σ.map C.read (C.read '' s) at he
  simpa only [Measure.map_apply C.read_meas ht,preimage_image_eq _ C.read_inj] using he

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
namespace Admitted
variable (A : U.Admitted ω D δ)
include A

theorem mass (u : U.states ω) : u.val.1.2 ⬝ᵥ u.val.1.1 = 1 := by
  have hc : Continuous (fun z : U.Cell ↦ z.1.2 ⬝ᵥ z.1.1) := by
    simp only [dotProduct]
    fun_prop
  apply (isClosed_eq hc (continuous_const (y := 1))).mem_of_mapClusterPt
    (show MapClusterPt u.val atTop (U.cell ω) from u.property)
  refine Eventually.of_forall fun b ↦ ?_
  change ((U.scaleAt ω b)⁻¹ • U.roofAt ω b) ⬝ᵥ
    (U.scaleAt ω b • (U.stage ω b).width) = 1
  have he : U.roofAt ω b ⬝ᵥ (U.stage ω b).width = 1 :=
    (U.stage ω b).area (U.normalized ω)
  rw [smul_dotProduct,dotProduct_smul,he,smul_eq_mul,smul_eq_mul,mul_one,
    inv_mul_cancel₀ (show 0 < U.scaleAt ω b from (A.reg.at_height b).pos).ne']

theorem probability (u : U.states ω) : IsProbabilityMeasure (A.Frame u).area :=
  (A.Frame u).prob (by rw [A.roof]; exact A.mass u)

end Admitted

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)

theorem eq_area {ν : Measure (P.rows A 0).Points} [IsProbabilityMeasure ν]
    (hv : (P.rows A 0).Invariant ν) : ν = (P.rows A 0).area := by
  have := A.probability (P.pt 0)
  exact P.vertical_unique A hv (P.rows A 0).v_area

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
namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)

theorem marginal {ν : Measure (P.rows A 0).Pair} [IsProbabilityMeasure ν]
    (hv : ∀ t, MeasurePreserving ((P.rows A 0).V.together.move t) ν ν)
    {f : (P.rows A 0).Pair → (P.rows A 0).Points} (hf : Measurable f)
    (he : ∀ t, f ∘ (P.rows A 0).V.together.move t = (P.rows A 0).V.move t ∘ f) :
    ν.map f = (P.rows A 0).area := by
  have : IsProbabilityMeasure (ν.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ,
    preimage_univ,measure_univ]⟩
  apply P.eq_area A
  intro t
  refine ⟨(P.rows A 0).vertical_meas t,?_⟩
  rw [Measure.map_map ((P.rows A 0).vertical_meas t) hf,← he t,
    ← Measure.map_map hf (hv _).measurable,(hv _).map_eq]

theorem marginals {ν : Measure (P.rows A 0).Pair} [IsProbabilityMeasure ν]
    (hv : ∀ t, MeasurePreserving ((P.rows A 0).V.together.move t) ν ν) :
    ν.map Prod.fst = (P.rows A 0).area ∧ ν.map Prod.snd = (P.rows A 0).area :=
  ⟨P.marginal A hv measurable_fst (fun _ ↦ rfl),P.marginal A hv measurable_snd (fun _ ↦ rfl)⟩

end Path
end PMix.Lineage.Atlas
end
