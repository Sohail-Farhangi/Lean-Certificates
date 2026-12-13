module

public import Szemeredi.WalkCorrelation
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction CompactlySupported

namespace Szemeredi.Walk
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type*} [MeasurableSpace X] {k : ℕ}

universe u

private def pairSystem {Y : Type*} [MeasurableSpace Y]
    (P : PSystem k G X) (Q : PSystem k G Y) : PSystem k G (X × Y) where
  μ := P.μ.prod Q.μ
  prob := inferInstance
  T a := Prod.map (P.T a) (Q.T a)
  one x := Prod.ext (P.one x.1) (Q.one x.2)
  mul a b x := Prod.ext (P.mul a b x.1) (Q.mul a b x.2)
  mp a := (P.mp a).prod (Q.mp a)

private def coord (c : G → ℝ) (a : G) : C(Orbit c, ℝ) :=
  ⟨fun x => x.val a, (continuous_apply a).comp continuous_subtype_val⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
private theorem coord_monomial {X : Type u} [MeasurableSpace X] (P : PSystem k G X)
    {A : Set X} (hA : MeasurableSet A) {f : C(Orbit (P.corr A), ℝ)}
    (hf : f ∈ Submonoid.closure (range (coord (P.corr A)))) :
    ∃ (Y : Type u) (_iY : MeasurableSpace Y) (Q : PSystem k G Y) (E : Fin (k+1) → Set Y),
      (∀ j, MeasurableSet (E j)) ∧
      ∀ g, f (orbitPoint (P.corr A) g) = Q.μ.real (cells Q E g) := by
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    refine ⟨X, inferInstance, P, fun j => P.T (prefixMap j a) ⁻¹' A,
      fun j => (P.mp _).measurable hA, ?_⟩
    intro g
    change P.μ.real (P.corner A (a * g)) = _
    apply congrArg P.μ.real
    ext x
    have hp : ∀ j : Fin (k+1), prefixMap j (a*g) = prefixMap j a * prefixMap j g := by
      intro j; funext i
      by_cases h : i.val < j.val <;> simp [prefixMap, h]
    simp only [PSystem.corner, cells, mem_ofPred_eq, hp, P.mul, mem_preimage]
  | one =>
    refine ⟨X, inferInstance, P, fun _ => Set.univ, fun _ => MeasurableSet.univ, ?_⟩
    intro g
    simp [cells]
  | mul f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨Y, iY, Q, E, hE, hf₁⟩ := h₁
    obtain ⟨Z, iZ, R, D, hD, hf₂⟩ := h₂
    refine ⟨Y × Z, inferInstance, pairSystem Q R, fun j => E j ×ˢ D j,
      fun j => (hE j).prod (hD j), ?_⟩
    intro g
    have he : cells (pairSystem Q R) (fun j => E j ×ˢ D j) g =
        cells Q E g ×ˢ cells R D g := by
      ext x
      simp only [cells, pairSystem, mem_ofPred_eq, mem_prod, forall_and]
      rfl
    rw [ContinuousMap.mul_apply, hf₁ g, hf₂ g, he]
    exact (measureReal_prod_prod _ _).symm

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {F : Finset G}

private def pull (e : G → Y) : C(Y, ℝ) →ₗ[ℝ] (G →ᵇ ℝ) where
  toFun f := (BoundedContinuousFunction.mkOfCompact f).compContinuous
    ⟨e, continuous_of_discreteTopology⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

omit [Group G] in
private theorem pull_apply (e : G → Y) (f : C(Y, ℝ)) (a : G) : pull e f a = f (e a) := rfl

private theorem mean_continuous (m : Stationary F) (e : G → Y) :
    Continuous (m.M.comp (pull e)) := by
  refine ((m.M.comp (pull e)).mkContinuous 1 ?_).continuous
  intro f
  have hb : ∀ x, |pull e f x| ≤ ‖f‖ :=
    fun x => by simpa only [Real.norm_eq_abs, pull_apply] using f.norm_coe_le_norm (e x)
  have hb' := m.mono (pull e f) (‖f‖ • (1 : G →ᵇ ℝ))
    (fun x => by simpa using (abs_le.mp (hb x)).2)
  have hb'' := m.mono ((-‖f‖) • (1 : G →ᵇ ℝ)) (pull e f)
    (fun x => by simpa using (abs_le.mp (hb x)).1)
  rw [LinearMap.comp_apply, Real.norm_eq_abs, one_mul, abs_le]
  constructor
  · simpa only [map_smul, m.normed, smul_eq_mul, mul_one] using hb''
  · simpa only [map_smul, m.normed, smul_eq_mul, mul_one] using hb'

private theorem law_of_mean [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (m : Stationary F)
    (e : G → Y) : ∃ ν : ProbabilityMeasure Y, ∀ f : C(Y, ℝ),
      (∫ x, f x ∂(ν : Measure Y)) = m.M (pull e f) := by
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun f := m.M (pull e f.toContinuousMap)
      map_add' f g := by
        change m.M (pull e (f.toContinuousMap + g.toContinuousMap)) = _
        rw [map_add, map_add]
      map_smul' t f := by
        change m.M (pull e (t • f.toContinuousMap)) = _
        rw [map_smul, map_smul]; rfl
      monotone' f g h := m.mono _ _ (fun x => h (e x)) }
  have he : ∀ f : C(Y, ℝ), (∫ x, f x ∂RealRMK.rieszMeasure Λ) = m.M (pull e f) := by
    intro f
    let g : C_c(Y, ℝ) := { f with hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
    exact RealRMK.integral_rieszMeasure Λ g
  have hp : IsProbabilityMeasure (RealRMK.rieszMeasure Λ) := by
    constructor
    rw [← ENNReal.toReal_eq_one_iff]
    change (RealRMK.rieszMeasure Λ).real univ = 1
    have h := he 1
    have ho : pull e 1 = 1 := by ext; rfl
    simpa only [ho, m.normed, ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] using h
  exact ⟨⟨_, hp⟩, he⟩

private theorem mean_shift (P : PSystem k G X) {A : Set X} (hA : MeasurableSet A)
    [CompactSpace (Orbit (P.corr A))] (m : Stationary F) (h : G) (hh : h ∈ F)
    (f : C(Orbit (P.corr A), ℝ)) :
    m.M (pull (fun g => orbitPoint (P.corr A) (h * g)) f) =
    m.M (pull (orbitPoint (P.corr A)) f) := by
  let c := P.corr A
  let B := Algebra.adjoin ℝ (range (coord c))
  have hsep : B.SeparatesPoints := by
    intro x y hne
    obtain ⟨a, ha⟩ : ∃ a, x.val a ≠ y.val a := by
      by_contra! h
      exact hne (Subtype.ext (funext h))
    exact ⟨_, ⟨coord c a, Algebra.subset_adjoin (mem_range_self a), rfl⟩, ha⟩
  let L := m.M.comp (pull (fun g => orbitPoint c (h * g)))
  let R := m.M.comp (pull (orbitPoint c))
  have hcl : IsClosed {u | L u = R u} :=
    isClosed_eq (mean_continuous m _) (mean_continuous m _)
  have hm : f ∈ closure (B : Set C(Orbit c, ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B hsep f
  refine closure_minimal (t := {u | L u = R u}) ?_ hcl hm
  intro u hu
  change u ∈ (Algebra.adjoin ℝ (range (coord c))).toSubmodule at hu
  rw [Algebra.adjoin_eq_span] at hu
  change L u = R u
  induction hu using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]
  | mem u hu =>
    obtain ⟨Y, iY, Q, E, hE, he⟩ := coord_monomial P hA hu
    have er : pull (orbitPoint c) u = event Q.μ (cells Q E) := by
      ext g; exact he g
    have el : pull (fun g => orbitPoint c (h * g)) u = left h (event Q.μ (cells Q E)) := by
      ext g; exact he (h * g)
    simp only [L, R, LinearMap.comp_apply, er, el]
    exact stationary_correlation m Q E hE h hh

/-- Every finite collection of shifts preserves a common law on the correlation hull. -/
private theorem finite_law [Countable G] (P : PSystem k G X) {A : Set X}
    (hA : MeasurableSet A) [CompactSpace (Orbit (P.corr A))]
    (F : Finset G) (hn : F.Nonempty) :
    ∃ μ : ProbabilityMeasure (Orbit (P.corr A)), ∀ h ∈ F,
      μ.map (rot (P.corr A) h) = μ := by
  obtain ⟨m⟩ := stationary_exists F hn
  let c := P.corr A
  obtain ⟨μ, hμ⟩ := law_of_mean m (orbitPoint c)
  refine ⟨μ, fun h hh => ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [ProbabilityMeasure.toMeasure_map, integral_map (rot_continuous c h).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  let v : C(Orbit c, ℝ) := f.toContinuousMap
  let w := v.comp ⟨rot c h, rot_continuous c h⟩
  change (∫ x, w x ∂(μ : Measure _)) = ∫ x, v x ∂(μ : Measure _)
  rw [hμ w, hμ v]
  have hw : pull (orbitPoint c) w = pull (fun g => orbitPoint c (h * g)) v := by
    ext g
    change v (rot c h (orbitPoint c g)) = v (orbitPoint c (h * g))
    rw [rot_orbitPoint]
  rw [hw]
  exact mean_shift P hA m h hh v

end Szemeredi.Walk

namespace Szemeredi.PSystem

/-- An invariant law on the orbit closure of the full multiple correlation.
A finite walk is used separately for each finite set of shifts, then compactness
combines these constraints. No amenability assumption enters either step. -/
theorem invariant_orbit_law {G X : Type*} [Group G] [Countable G] [MeasurableSpace X]
    {k : ℕ} (P : PSystem k G X) (A : Set X) (hA : MeasurableSet A) :
    ∃ μ : ProbabilityMeasure (Orbit (P.corr A)), ∀ a,
      MeasurePreserving (rot (P.corr A) a) (μ : Measure _) μ := by
  classical
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let c := P.corr A
  let : CompactSpace (Orbit c) := isCompact_iff_compactSpace.mp
    (orbit_isCompact (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩))
  let D := fun a : G => {ν : ProbabilityMeasure (Orbit c) | ν.map (rot c a) = ν}
  have hc : ∀ a, IsClosed (D a) := fun a =>
    isClosed_eq (ProbabilityMeasure.continuous_map (rot_continuous c a)) continuous_id
  have hf : ∀ F : Finset G, (⋂ a ∈ F, D a).Nonempty := by
    intro F
    obtain ⟨ν, hν⟩ := Walk.finite_law P hA (insert 1 F) (Finset.insert_nonempty _ _)
    exact ⟨ν, mem_iInter₂.mpr fun a ha => hν _ (Finset.mem_insert_of_mem ha)⟩
  obtain ⟨μ, hμ⟩ := CompactSpace.iInter_nonempty hc hf
  refine ⟨μ, fun a => ⟨(rot_continuous c a).measurable, ?_⟩⟩
  exact congrArg ProbabilityMeasure.toMeasure
    (show μ.map (rot c a) = μ from mem_iInter.mp hμ a)

end Szemeredi.PSystem
