module

public import Szemeredi.WalkFunctions
public import Szemeredi.Mixed
public import Szemeredi.WAP
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Orbit laws furnished by every full-support stationary mean -/
@[expose] public section
noncomputable section
open Set MeasureTheory Szemeredi.Amenable
open scoped BoundedContinuousFunction
namespace Szemeredi.Walk
universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type*} [MeasurableSpace X] {k : ℕ}

def simultaneous {Y : Type*} [MeasurableSpace Y]
    (P : PSystem k G X) (Q : PSystem k G Y) : PSystem k G (X × Y) where
  μ := P.μ.prod Q.μ
  prob := inferInstance
  T a := Prod.map (P.T a) (Q.T a)
  one x := Prod.ext (P.one x.1) (Q.one x.2)
  mul a b x := Prod.ext (P.mul a b x.1) (Q.mul a b x.2)
  mp a := (P.mp a).prod (Q.mp a)

def evaluation (c : G → ℝ) (a : G) : C(Orbit c, ℝ) :=
  ⟨fun x => x.val a, (continuous_apply a).comp continuous_subtype_val⟩

def Observable.tensor {Y : Type*} [MeasurableSpace Y]
    (u : Observable X) (v : Observable Y) : Observable (X × Y) :=
  (u.pull measurable_fst).mul (v.pull measurable_snd)

theorem correlation_tensor {Y : Type*} [MeasurableSpace Y]
    (P : PSystem k G X) (Q : PSystem k G Y)
    (u : Fin (k+1) → Observable X) (v : Fin (k+1) → Observable Y) (g : G) :
    correlation (simultaneous P Q) (fun j => (u j).tensor (v j)) g =
      correlation P u g * correlation Q v g := by
  simp only [correlation_apply,simultaneous,Observable.tensor,Observable.pull,Observable.mul,
    Function.comp_apply,Prod.map_fst,Prod.map_snd,Finset.prod_mul_distrib]
  exact integral_prod_mul (μ := P.μ) (ν := Q.μ) (raw P u g).f (raw Q v g).f

theorem monomial {X : Type u} [MeasurableSpace X] (P : PSystem k G X)
    (u : Fin (k+1) → Observable X) {f : C(Orbit (correlation P u), ℝ)}
    (hf : f ∈ Submonoid.closure (range (evaluation (correlation P u)))) :
    ∃ (Y : Type u) (_ : MeasurableSpace Y) (Q : PSystem k G Y) (v : Fin (k+1) → Observable Y),
      ∀ g, f (orbitPoint (correlation P u) g) = correlation Q v g := by
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    refine ⟨X,inferInstance,P,fun j => (u j).pull (P.mp (prefixMap j a)).measurable,fun g => ?_⟩
    change correlation P u (a*g) = _
    simp only [correlation_apply,prefix_mul,P.mul,Observable.pull,Function.comp_apply]
  | one =>
    let w : Observable X := ⟨fun _ => 1,measurable_const,1,fun _ => (norm_one (α := ℝ)).le⟩
    refine ⟨X,inferInstance,P,fun _ => w,fun g => ?_⟩
    simp [correlation_apply,w]
  | mul f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨Y,iY,Q,v,hv⟩ := h₁
    obtain ⟨Z,iZ,R,w,hw⟩ := h₂
    refine ⟨Y × Z,inferInstance,simultaneous Q R,fun j => (v j).tensor (w j),fun g => ?_⟩
    rw [ContinuousMap.mul_apply,hv,hw,correlation_tensor]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {p : Weight G} {m : Mean G}

def restrictTo (e : G → Y) : C(Y, ℝ) →ₗ[ℝ] (G →ᵇ ℝ) where
  toFun f := observe e f f.continuous
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

omit [Group G] in
theorem mean_restrict (m : Mean G) (e : G → Y) :
    Continuous (m.M.comp (restrictTo e)) := by
  refine ((m.M.comp (restrictTo e)).mkContinuous 1 ?_).continuous
  intro f
  rw [one_mul,LinearMap.comp_apply,Real.norm_eq_abs]
  exact (m.bound _).trans ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    fun x => f.norm_coe_le_norm (e x))

theorem StationaryFor.orbit_observable (hm : StationaryFor p m)
    (P : PSystem k G X) (u : Fin (k+1) → Observable X)
    [CompactSpace (Orbit (correlation P u))] (h : G)
    (f : C(Orbit (correlation P u), ℝ)) :
    m.M (restrictTo (fun g => orbitPoint (correlation P u) (h*g)) f) =
    m.M (restrictTo (orbitPoint (correlation P u)) f) := by
  let c := correlation P u
  let B := Algebra.adjoin ℝ (range (evaluation c))
  have hsep : B.SeparatesPoints := by
    intro x y hne
    obtain ⟨a,ha⟩ : ∃ a, x.val a ≠ y.val a := by
      by_contra! h
      exact hne (Subtype.ext (funext h))
    exact ⟨_,⟨evaluation c a,Algebra.subset_adjoin (mem_range_self a),rfl⟩,ha⟩
  let L := m.M.comp (restrictTo (fun g => orbitPoint c (h*g)))
  let R := m.M.comp (restrictTo (orbitPoint c))
  have hcl : IsClosed {v | L v = R v} :=
    isClosed_eq (mean_restrict m _) (mean_restrict m _)
  have hf : f ∈ closure (B : Set C(Orbit c, ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B hsep f
  refine closure_minimal (t := {v | L v = R v}) ?_ hcl hf
  intro v hv
  change v ∈ (Algebra.adjoin ℝ (range (evaluation c))).toSubmodule at hv
  rw [Algebra.adjoin_eq_span] at hv
  change L v = R v
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ hx => rw [map_smul,map_smul,hx]
  | mem v hv =>
    obtain ⟨Z,iZ,Q,w,he⟩ := monomial P u hv
    have er : restrictTo (orbitPoint c) v = correlation Q w := by ext g; exact he g
    have el : restrictTo (fun g => orbitPoint c (h*g)) v = left h (correlation Q w) := by
      ext g; exact he (h*g)
    simp only [L,R,LinearMap.comp_apply,er,el]
    exact hm.correlation_invariant Q w h

omit [DiscreteTopology G] in
theorem compact_orbit (c : G →ᵇ ℝ) : CompactSpace (Orbit c) := by
  have hs : IsCompact {y : G → ℝ | ∀ t, y t ∈ Set.Icc (-‖c‖) ‖c‖} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  apply isCompact_iff_compactSpace.mp
  apply hs.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hs.isClosed
  rintro _ ⟨g,rfl⟩
  intro t
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using c.norm_coe_le_norm (t*g))

variable [Countable G]

/-- The Riesz law of an arbitrary stationary mean is invariant under all shifts. -/
theorem StationaryFor.orbit_law (hm : StationaryFor p m)
    (P : PSystem k G X) (u : Fin (k+1) → Observable X) :
    let c := correlation P u
    let _ := compact_orbit c
    ∃ ν : ProbabilityMeasure (Orbit c),
      (∀ f : C(Orbit c, ℝ), (∫ x, f x ∂(ν : Measure _)) = m.M (restrictTo (orbitPoint c) f)) ∧
      ∀ h, MeasurePreserving (rot c h) (ν : Measure _) ν := by
  let c := correlation P u
  let _ := compact_orbit c
  obtain ⟨ν,hν⟩ := realize m (orbitPoint c)
  refine ⟨ν,fun f => hν _ f.continuous,fun h => ⟨(rot_continuous c h).measurable,?_⟩⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (rot_continuous c h).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  let v : C(Orbit c, ℝ) := f.toContinuousMap
  let w := v.comp ⟨rot c h,rot_continuous c h⟩
  change (∫ x, w x ∂(ν : Measure _)) = ∫ x, v x ∂(ν : Measure _)
  rw [hν _ w.continuous,hν _ v.continuous]
  have hw : observe (orbitPoint c) w w.continuous =
      restrictTo (fun g => orbitPoint c (h*g)) v := by
    ext g
    change v (rot c h (orbitPoint c g)) = v (orbitPoint c (h*g))
    rw [rot_orbitPoint]
  rw [hw]
  exact hm.orbit_observable P u h v

theorem has_correlation_law (P : PSystem k G X) (u : Fin (k+1) → Observable X) :
    HasOrbitLaw (correlation P u) := by
  obtain ⟨p⟩ := weight_exists G
  obtain ⟨m,hm⟩ := stationaryFor_exists p
  obtain ⟨ν,_,hi⟩ := hm.orbit_law P u
  exact ⟨ν,hi⟩

/-- Proposition 3.6 for arbitrary bounded measurable real inputs. -/
theorem common_translate_density (P : PSystem k G X) (u : Fin (k+1) → Observable X)
    (F : Finset G) {q : ℕ} (hq : 0 < q) {b t : ℝ} (hbt : b < t)
    (h : IPstar q (common (above (correlation P u) t) F)) :
    lower q ≤ dmp (common (above (correlation P u) b) F) :=
  density_common (has_correlation_law P u) F hq hbt h

end Szemeredi.Walk
