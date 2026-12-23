module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Dynamics.Minimal
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Algebra.Semigroup
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Ultrafilter
public import Mathlib.Topology.UrysohnsLemma

/-! # Multiple topological recurrence along generalized polynomials without measurable recurrence

Theorem A and equation (1.4). See the last section for the joint conclusion.
Sources, credits and build instructions are in README.txt and LICENSE. -/

@[expose] public section

/-! ## Witness.Core -/

section
namespace Witness

/-- No zero time counts as a return. -/
def UnboundedTimes (S : Set ℕ) : Prop := 0 ∉ S ∧ ∀ B, ∃ n ∈ S, B < n

end Witness
end

/-! ## Witness.Times -/

/-! The one-variable convention of Definition 2.1. No rational-coefficient or
continuity assumption is placed on the factor in the ideal rule. -/
section
noncomputable section
namespace Witness
open Finset

abbrev Time := ℤ → ℤ
def lin {k : ℕ} (a : Fin k → ℝ) (p : Fin k → Time) (n : ℤ) : ℝ :=
  ∑ i, a i * p i n

inductive GP : Time → Prop
  | const (z : ℤ) : GP (fun _ => z)
  | var : GP id
  | add {p q} : GP p → GP q → GP (fun n => p n + q n)
  | neg {p} : GP p → GP (fun n => -p n)
  | mul {p q} : GP p → GP q → GP (fun n => p n * q n)
  | floor {k : ℕ} (a : Fin k → ℝ) (p : Fin k → Time) :
      (∀ i, GP (p i)) → GP (fun n => ⌊lin a p n⌋)

inductive Admissible : Time → Prop
  | zero : Admissible (fun _ => 0)
  | var : Admissible id
  | add {p q} : Admissible p → Admissible q → Admissible (fun n => p n + q n)
  | neg {p} : Admissible p → Admissible (fun n => -p n)
  | ideal {p q} : Admissible p → GP q → Admissible (fun n => p n * q n)
  | floor {k : ℕ} (θ : ℝ) (h : 0 < θ) (h' : θ < 1)
      (a : Fin k → ℝ) (p : Fin k → Time) :
      (∀ i, Admissible (p i)) → Admissible (fun n => ⌊θ + lin a p n⌋)

theorem Admissible.at_zero {p : Time} (hp : Admissible p) : p 0 = 0 := by
  induction hp with
  | zero | var => rfl
  | add _ _ ha hb => simp [ha, hb]
  | neg _ ha => simp [ha]
  | ideal _ _ ha => simp [ha]
  | floor θ h h' a p _ ih =>
    simp only [lin, ih, Int.cast_zero, mul_zero, sum_const_zero, add_zero]
    exact Int.floor_eq_zero_iff.mpr ⟨h.le, h'⟩

/-- Ties go down. -/
def rnd (x : ℝ) : ℤ := -⌊1/2 - x⌋

inductive Centered : (ℤ → ℝ) → Prop
  | zero : Centered (fun _ => 0)
  | var : Centered (fun n => n)
  | add {p q} : Centered p → Centered q → Centered (fun n => p n + q n)
  | mul {p q} : Centered p → Centered q → Centered (fun n => p n * q n)
  | scale (a : ℝ) {p} : Centered p → Centered (fun n => a * p n)
  | round {p} : Centered p → Centered (fun n => rnd (p n))

def IntegralCentered (p : Time) : Prop := Centered fun n => p n

end Witness
end
end

/-! ## Witness.OpenReturns -/

/-! The compactness argument for the two formulations in Theorem A(1). -/
section
namespace Witness

def ColorReturns (S : Set ℕ) : Prop :=
  ∀ {k : ℕ} (q : Fin k → Time), (∀ i, Admissible (q i)) →
  ∀ {r : ℕ} (c : ℤ → Fin r) (B : ℕ), ∃ n ∈ S, B < n ∧
    ∃ a : ℤ, ∀ i, c (a + q i n) = c a

def OpenReturns (S : Set ℕ) : Prop :=
  ∀ {k : ℕ} (q : Fin k → Time), (∀ i, Admissible (q i)) →
  ∀ {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X] (R : X ≃ₜ X),
    (∀ x, Dense (Set.range (fun n : ℤ => (R ^ n) x))) →
    ∀ W : Set X, IsOpen W → W.Nonempty → ∀ B : ℕ,
      ∃ n ∈ S, B < n ∧ ∃ x ∈ W, ∀ i, (R ^ q i n) x ∈ W

theorem ColorReturns.openReturns {S : Set ℕ} (h : ColorReturns S) : OpenReturns S := by
  classical
  intro k q hq X _ _ _ R hR W ho hW B
  let U := fun n : ℤ => (R ^ n) ⁻¹' W
  have cover : Set.univ ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨_, ⟨n, rfl⟩, hx⟩ := (hR x).exists_mem_open ho hW
    exact Set.mem_iUnion.mpr ⟨n, hx⟩
  obtain ⟨D, hD⟩ := isCompact_univ.elim_finite_subcover U
    (fun n => ho.preimage (R ^ n).continuous) cover
  obtain ⟨x, _⟩ := hW
  have hch (a : ℤ) : ∃ i : D, (R ^ i.val) ((R ^ a) x) ∈ W := by
    obtain ⟨d, hd, hx⟩ := Set.mem_iUnion₂.mp (hD (Set.mem_univ ((R ^ a) x)))
    exact ⟨⟨d, hd⟩, hx⟩
  choose col hcol using hch
  let e := Fintype.equivFin D
  obtain ⟨n, hn, hB, a, ha⟩ := h q hq (fun a => e (col a)) B
  refine ⟨n, hn, hB, _, hcol a, fun i => ?_⟩
  have hc := hcol (a + q i n)
  rw [e.injective (ha i)] at hc
  rw [← Homeomorph.mul_apply, ← zpow_add] at hc
  rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add,
    show q i n + (col a).val + a = (col a).val + (a + q i n) by abel]
  exact hc

end Witness
end

/-! ## Mixing.WeakOperatorCompactness -/

/-!
# Weak operator compactness for Hilbert-space contractions

Transport Banach–Alaoglu through the Riesz isometry for the vector balls.
The product of the vector balls is compact, and the equations for a
linear operator cut out a closed subset.
-/

section

open Set
open scoped ComplexConjugate Topology

namespace Mixing

section HilbertBalls

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem isCompact_weakHilbert_ball (r : ℝ) :
    IsCompact {u : WeakSpace ℂ E | ‖(toWeakSpace ℂ E).symm u‖ ≤ r} := by
  let R := InnerProductSpace.toDual ℂ E
  let inverse (f : WeakDual ℂ E) : WeakSpace ℂ E :=
    toWeakSpace ℂ E (R.symm (WeakDual.toStrongDual f))
  have hcont : Continuous inverse := by
    apply WeakBilin.continuous_of_continuous_eval
    intro y
    let v := R.symm y
    have h (f : WeakDual ℂ E) : y (R.symm (WeakDual.toStrongDual f)) = conj (f v) := by
      calc
        _ = inner ℂ v (R.symm (WeakDual.toStrongDual f)) :=
          InnerProductSpace.toDual_symm_apply.symm
        _ = conj (inner ℂ (R.symm (WeakDual.toStrongDual f)) v) :=
          (inner_conj_symm v _).symm
        _ = conj (f v) := congrArg (starRingEnd ℂ)
          (InnerProductSpace.toDual_symm_apply (x := v) (y := WeakDual.toStrongDual f))
    change Continuous (fun f : WeakDual ℂ E ↦ y (R.symm (WeakDual.toStrongDual f)))
    simp_rw [h]
    exact Complex.continuous_conj.comp (WeakBilin.eval_continuous _ v)
  have hset : inverse '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r) =
      {u : WeakSpace ℂ E | ‖(toWeakSpace ℂ E).symm u‖ ≤ r} := by
    ext u
    constructor
    · rintro ⟨f, hf, rfl⟩
      change dist (WeakDual.toStrongDual f) 0 ≤ r at hf
      change ‖R.symm (WeakDual.toStrongDual f)‖ ≤ r
      rw [R.symm.norm_map]
      rwa [dist_zero_right] at hf
    · intro hu
      let x := (toWeakSpace ℂ E).symm u
      refine ⟨(R x).toWeakDual, ?_, ?_⟩
      · change dist (R x) 0 ≤ r
        rw [dist_zero_right, R.norm_map]
        exact hu
      · change toWeakSpace ℂ E (R.symm (R x)) = u
        rw [R.symm_apply_apply, LinearEquiv.apply_symm_apply]
  rw [← hset]
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) r).image hcont

end HilbertBalls

section OperatorBalls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A weakly compact vector ball at every radius gives weak operator
compactness of each operator ball. -/
theorem isCompact_wot_operatorBall_of_compact_vectorBalls (R : ℝ) (hR : 0 ≤ R)
    (hballs : ∀ r : ℝ, IsCompact {u : WeakSpace ℂ E | ‖(toWeakSpace ℂ E).symm u‖ ≤ r}) :
    IsCompact {T : E →WOT[ℂ] E | ‖T.toCLM‖ ≤ R} := by
  let ball (x : E) : Set (WeakSpace ℂ E) := {u | ‖(toWeakSpace ℂ E).symm u‖ ≤ R * ‖x‖}
  let addEq (x y : E) : Set (E → WeakSpace ℂ E) := {u | u (x + y) = u x + u y}
  let smulEq (c : ℂ) (x : E) : Set (E → WeakSpace ℂ E) := {u | u (c • x) = c • u x}
  let equations := (⋂ x, ⋂ y, addEq x y) ∩ (⋂ c, ⋂ x, smulEq c x)
  let good := Set.pi Set.univ ball ∩ equations
  have hEq : IsClosed equations := by
    apply IsClosed.inter
    · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
    · exact isClosed_iInter fun c ↦ isClosed_iInter fun x ↦
        isClosed_eq (continuous_apply (c • x)) ((continuous_apply x).const_smul c)
  have hcompact : IsCompact good :=
    (isCompact_univ_pi fun x ↦ hballs (R * ‖x‖)).inter_right hEq
  have hbound (u : good) (x : E) : ‖(toWeakSpace ℂ E).symm (u.val x)‖ ≤ R * ‖x‖ :=
    u.property.1 x (mem_univ x)
  let linear (u : good) : E →ₗ[ℂ] E :=
    { toFun := fun x ↦ (toWeakSpace ℂ E).symm (u.val x)
      map_add' := fun x y ↦ by
        have h : u.val (x + y) = u.val x + u.val y :=
          mem_iInter.1 (mem_iInter.1 u.property.2.1 x) y
        rw [h, map_add]
      map_smul' := fun c x ↦ by
        have h : u.val (c • x) = c • u.val x :=
          mem_iInter.1 (mem_iInter.1 u.property.2.2 c) x
        rw [h, map_smul]
        rfl }
  let operator (u : good) : E →WOT[ℂ] E :=
    ContinuousLinearMapWOT.ofCLM ((linear u).mkContinuous R (hbound u))
  have hcont : Continuous operator := by
    apply ContinuousLinearMapWOT.continuous_of_dual_apply_continuous
    intro x f
    change Continuous (fun u : good ↦ f ((toWeakSpace ℂ E).symm (u.val x)))
    exact (WeakBilin.eval_continuous (topDualPairing ℂ E).flip f).comp
      ((continuous_apply x).comp continuous_subtype_val)
  have hsurj : Set.range operator = {T : E →WOT[ℂ] E | ‖T.toCLM‖ ≤ R} := by
    ext T
    constructor
    · rintro ⟨u, rfl⟩
      exact ContinuousLinearMap.opNorm_le_bound _ hR (hbound u)
    · intro hT
      have hT' : ‖T.toCLM‖ ≤ R := hT
      let u (x : E) := toWeakSpace ℂ E (T x)
      have hu : u ∈ good := by
        refine ⟨fun x _ ↦ ?_, ?_, ?_⟩
        · change ‖(toWeakSpace ℂ E).symm (toWeakSpace ℂ E (T x))‖ ≤ R * ‖x‖
          rw [LinearEquiv.symm_apply_apply]
          exact T.toCLM.le_of_opNorm_le hT' x
        · exact mem_iInter.2 fun x ↦ mem_iInter.2 fun y ↦ by
            change u (x + y) = u x + u y
            simp [u, map_add]
        · exact mem_iInter.2 fun c ↦ mem_iInter.2 fun x ↦ by
            change u (c • x) = c • u x
            simp [u, map_smul]
      refine ⟨⟨u, hu⟩, ?_⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      apply ContinuousLinearMap.ext
      intro x
      exact (toWeakSpace ℂ E).symm_apply_apply (T x)
  let : CompactSpace good := isCompact_iff_compactSpace.mp hcompact
  rw [← hsurj]
  exact isCompact_range hcont

end OperatorBalls

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem isCompact_wot_contractions :
    IsCompact {T : E →WOT[ℂ] E | ‖T.toCLM‖ ≤ 1} :=
  isCompact_wot_operatorBall_of_compact_vectorBalls 1 zero_le_one isCompact_weakHilbert_ball

end Mixing
end

/-! ## Mixing.UltrafilterAction -/

/-!
# The ultrafilter operator action

The paper uses additive notation for its group. Here the group law is written
multiplicatively, so that the paper's `p+q` appears as `p*q`.
-/

section

open Filter Set
open scoped ComplexConjugate Topology

namespace Mixing

noncomputable section

/-- The Stone–Čech product on ultrafilters of a discrete semigroup. -/
scoped instance ultrafilterSemigroup {S : Type*} [Semigroup S] : Semigroup (Ultrafilter S) :=
  Ultrafilter.semigroup

/-- Evaluation of the Stone–Čech extension gives the ultrafilter limit. -/
theorem tendsto_ultrafilterExtend {S T : Type*} [TopologicalSpace T] [T2Space T]
    [CompactSpace T] (f : S → T) (p : Ultrafilter S) :
    Tendsto f (p : Filter S) (𝓝 (Ultrafilter.extend f p)) :=
  ultrafilter_extend_eq_iff.mp rfl

/-- The extension of a homomorphism to a compact Hausdorff semitopological
semigroup preserves multiplication. -/
theorem ultrafilterExtend_mul {S T : Type*} [Semigroup S] [Semigroup T] [TopologicalSpace T]
    [T2Space T] [CompactSpace T] (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) (p q : Ultrafilter S) :
    Ultrafilter.extend f (p * q) = Ultrafilter.extend f p * Ultrafilter.extend f q := by
  apply ultrafilter_extend_eq_iff.mpr
  change Tendsto f ((p * q : Ultrafilter S) : Filter S) _
  rw [Filter.tendsto_def]
  intro neighborhood hNeighborhood
  obtain ⟨V, hSubset, hOpen, hProduct⟩ := mem_nhds_iff.mp hNeighborhood
  change ∀ᶠ s in ((p * q : Ultrafilter S) : Filter S), f s ∈ neighborhood
  rw [Ultrafilter.eventually_mul]
  have hOuter : ∀ᶠ x in (p : Filter S), f x * Ultrafilter.extend f q ∈ V :=
    (((continuousRight _).tendsto _).comp (tendsto_ultrafilterExtend f p)).eventually
      (hOpen.mem_nhds hProduct)
  filter_upwards [hOuter] with x hx
  have hInner : ∀ᶠ y in (q : Filter S), f x * f y ∈ V :=
    (((continuousLeft _).tendsto _).comp (tendsto_ultrafilterExtend f q)).eventually
      (hOpen.mem_nhds hx)
  filter_upwards [hInner] with y hy
  rw [map_mul]
  exact hSubset hy

section Operators

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The original unitary action as a homomorphism into continuous linear maps. -/
def linearRepresentation (U : G →* (H ≃ₗᵢ[ℂ] H)) : G →ₙ* (H →L[ℂ] H) where
  toFun g := (U g).toContinuousLinearEquiv.toContinuousLinearMap
  map_mul' g h := by
    ext x
    change U (g * h) x = U g (U h x)
    rw [map_mul]
    rfl

/-- The original unitary action viewed in the weak operator topology. -/
def weakRepresentation (U : G →* (H ≃ₗᵢ[ℂ] H)) : G →ₙ* (H →WOT[ℂ] H) :=
  ContinuousLinearMapWOT.ringEquiv.symm.toMulHom.comp (linearRepresentation U)

/-- The weak operator closure of the original unitary action as a semigroup. -/
def weakOperatorClosure (U : G →* (H ≃ₗᵢ[ℂ] H)) : Subsemigroup (H →WOT[ℂ] H) :=
  (weakRepresentation U).srange.topologicalClosure

/-- The canonical map from the group into the weak operator closure. -/
def weakClosureInclusion (U : G →* (H ≃ₗᵢ[ℂ] H)) : G →ₙ* weakOperatorClosure U :=
  (weakRepresentation U).codRestrict (weakOperatorClosure U) fun g => subset_closure ⟨g, rfl⟩

/-- Equation (4), the weak operator closure is commutative for an abelian group. -/
theorem weakOperatorClosure_commutative [IsMulCommutative G]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) : IsMulCommutative (weakOperatorClosure U) := by
  have : IsMulCommutative (weakRepresentation U).srange := by
    apply IsMulCommutative.of_setLike_mul_comm
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm' a b]
  exact inferInstanceAs (IsMulCommutative (weakRepresentation U).srange.topologicalClosure)

variable [CompleteSpace H] (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- Equation (4), the weak operator closure of the representation is compact. -/
theorem weakOperatorClosure_isCompact : IsCompact (weakOperatorClosure U : Set (H →WOT[ℂ] H)) :=
  isCompact_wot_contractions.of_isClosed_subset isClosed_closure
    (closure_minimal (by
      rintro _ ⟨g, rfl⟩
      change ‖linearRepresentation U g‖ ≤ 1
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        change ‖U g x‖ ≤ 1 * ‖x‖
        rw [LinearIsometryEquiv.norm_map, one_mul]) isCompact_wot_contractions.isClosed)

instance weakOperatorClosure_compactSpace : CompactSpace (weakOperatorClosure U) :=
  isCompact_iff_compactSpace.mp (weakOperatorClosure_isCompact U)

/-- The weak operator ultrafilter limit, denoted by `U^p` in the paper. -/
noncomputable def ultrafilterOperator (p : Ultrafilter G) : H →L[ℂ] H :=
  (Ultrafilter.extend (weakClosureInclusion U) p).1.toCLM

/-- The ultrafilter action is the weak operator limit of the original representation. -/
theorem tendsto_ultrafilterOperator (p : Ultrafilter G) :
    Tendsto (weakRepresentation U) (p : Filter G)
      (𝓝 (ContinuousLinearMapWOT.ofCLM (ultrafilterOperator U p))) :=
  (continuous_subtype_val.tendsto _).comp (tendsto_ultrafilterExtend (weakClosureInclusion U) p)

/-- The coefficient formula for the weak operator ultrafilter limit. -/
theorem tendsto_ultrafilterOperator_coeff (p : Ultrafilter G) (x y : H) :
    Tendsto (fun g => inner ℂ x (U g y)) (p : Filter G)
      (𝓝 (inner ℂ x (ultrafilterOperator U p y))) := by
  exact ((ContinuousLinearMapWOT.continuous_dual_apply y
    (InnerProductSpace.toDual ℂ H x)).tendsto _).comp (tendsto_ultrafilterOperator U p)

/-- Every operator in the ultrafilter action is contractive. -/
theorem ultrafilterOperator_norm_le_one (p : Ultrafilter G) : ‖ultrafilterOperator U p‖ ≤ 1 := by
  apply closure_minimal _ (isCompact_wot_contractions (E := H)).isClosed
    (Ultrafilter.extend (weakClosureInclusion U) p).2
  rintro _ ⟨g, rfl⟩
  change ‖linearRepresentation U g‖ ≤ 1
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    change ‖U g x‖ ≤ 1 * ‖x‖
    rw [LinearIsometryEquiv.norm_map, one_mul]

/-- Equation (5), the homomorphism law for ultrafilter operators. -/
theorem ultrafilterOperator_mul (p q : Ultrafilter G) :
    ultrafilterOperator U (p * q) = ultrafilterOperator U p * ultrafilterOperator U q := by
  unfold ultrafilterOperator
  rw [ultrafilterExtend_mul continuous_const_mul continuous_mul_const]
  rfl

/-- The ultrafilter obtained by applying group inversion, denoted by `-p` in the paper. -/
def inverseUltrafilter (p : Ultrafilter G) : Ultrafilter G := p.map Inv.inv

/-- Proposition 2(i), inversion of an ultrafilter corresponds to the Hilbert adjoint. -/
theorem ultrafilterOperator_inverse (p : Ultrafilter G) :
    ultrafilterOperator U (inverseUltrafilter p) = (ultrafilterOperator U p).adjoint := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have hInv := tendsto_ultrafilterOperator_coeff U (inverseUltrafilter p) x y
  have hInv' : Tendsto (fun g : G => inner ℂ x (U g⁻¹ y)) (p : Filter G)
      (𝓝 (inner ℂ x (ultrafilterOperator U (inverseUltrafilter p) y))) :=
    hInv.comp tendsto_map
  have hc := (Complex.continuous_conj.tendsto _).comp (tendsto_ultrafilterOperator_coeff U p y x)
  have hEq (g : G) : inner ℂ x (U g⁻¹ y) = conj (inner ℂ y (U g x)) := by
    rw [inner_conj_symm, map_inv]
    change inner ℂ x (((U g).symm : H →L[ℂ] H) y) = _
    rw [← LinearIsometryEquiv.adjoint_eq_symm]
    exact ContinuousLinearMap.adjoint_inner_right (U g : H →L[ℂ] H) x y
  simp only [hEq] at hInv'
  rw [inner_conj_symm, ← (ContinuousLinearMap.adjoint_inner_right (ultrafilterOperator U p) x y)] at hc
  exact tendsto_nhds_unique hInv' hc

/-- Proposition 2(i), all operators in the action of an abelian group are normal. -/
theorem ultrafilterOperator_normal [IsMulCommutative G] (p : Ultrafilter G) :
    IsStarNormal (ultrafilterOperator U p) := by
  constructor
  change (ultrafilterOperator U p).adjoint * ultrafilterOperator U p =
    ultrafilterOperator U p * (ultrafilterOperator U p).adjoint
  rw [← ultrafilterOperator_inverse U p]
  let _ := weakOperatorClosure_commutative U
  exact congrArg (fun T : weakOperatorClosure U => T.1.toCLM)
    (mul_comm' (Ultrafilter.extend (weakClosureInclusion U) (inverseUltrafilter p))
      (Ultrafilter.extend (weakClosureInclusion U) p))

omit [CompleteSpace H] in
/-- Any two ultrafilter operators commute for an abelian group. -/
theorem ultrafilterOperator_commute_pair [IsMulCommutative G] (p q : Ultrafilter G) :
    Commute (ultrafilterOperator U p) (ultrafilterOperator U q) := by
  let _ := weakOperatorClosure_commutative U
  exact congrArg (fun T : weakOperatorClosure U => T.1.toCLM)
    (mul_comm' (Ultrafilter.extend (weakClosureInclusion U) p)
      (Ultrafilter.extend (weakClosureInclusion U) q))

/-- A representation is `𝒰`-mixing if all operators corresponding to `p ∈ 𝒰` vanish. -/
def IsUMixing (P : Set (Ultrafilter G)) : Prop :=
  ∀ p ∈ P, ultrafilterOperator U p = 0

end Operators

end

end Mixing
end

/-! ## Mixing.NormalOperator -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Normal operators and the image–kernel decomposition -/

section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace Mixing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Lemma 4, equation (1). The image is the algebraic range of a bounded operator. -/
theorem normal_range_orthogonal (T : H →L[ℂ] H) (hT : IsStarNormal T) :
    T.rangeᗮ = T.ker :=
  hT.orthogonal_range

/-- Lemma 4, equation (2). The norm closure of the image and the kernel are complementary. -/
theorem normal_rangeClosure_isCompl_ker (T : H →L[ℂ] H) (hT : IsStarNormal T) :
    IsCompl T.range.topologicalClosure T.ker := by
  rw [← normal_range_orthogonal T hT, ← T.range.orthogonal_orthogonal_eq_closure]
  exact T.rangeᗮ.isCompl_orthogonal.symm

/-- Lemma 5, with the span of the union of the ranges written as an indexed supremum. -/
theorem normal_iInf_ker_orthogonal {ι : Type*} (T : ι → (H →L[ℂ] H))
    (hT : ∀ i, IsStarNormal (T i)) :
    (⨅ i, (T i).ker)ᗮ = (⨆ i, (T i).range).topologicalClosure := by
  simp_rw [← normal_range_orthogonal (T _) (hT _)]
  rw [Submodule.iInf_orthogonal, Submodule.orthogonal_orthogonal_eq_closure]

/-- Lemma 5 in the closed-linear-span form stated in the paper. -/
theorem normal_iInf_ker_orthogonal_eq_span {ι : Type*} (T : ι → (H →L[ℂ] H))
    (hT : ∀ i, IsStarNormal (T i)) :
    (⨅ i, (T i).ker)ᗮ =
      (Submodule.span ℂ (⋃ i, ((T i).range : Set H))).topologicalClosure := by
  simpa only [Submodule.span_iUnion, Submodule.span_eq] using normal_iInf_ker_orthogonal T hT

/-- Operators with the same kernel have this kernel for their product if the right
factor is normal. -/
theorem ker_mul_eq_ker_of_right_normal {A B : H →L[ℂ] H}
    (hB : IsStarNormal B) (hAB : A.ker = B.ker) :
    (A * B).ker = B.ker := by
  ext x
  change A (B x) = 0 ↔ B x = 0
  constructor
  · intro h
    have h₁ : B x ∈ B.range := ⟨x, rfl⟩
    have h₂ : B x ∈ B.rangeᗮ := by
      rw [normal_range_orthogonal B hB, ← hAB]
      exact h
    exact (Submodule.disjoint_def.mp B.range.orthogonal_disjoint) (B x) h₁ h₂
  · intro h
    rw [h, map_zero]

/-- Proposition 2(ii) for positive powers. -/
theorem normal_ker_pow (T : H →L[ℂ] H) (hT : IsStarNormal T) {n : ℕ} (hn : 0 < n) :
    (T ^ n).ker = T.ker := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction k with
  | zero => exact congrArg (fun A : H →L[ℂ] H ↦ A.ker) (pow_one T)
  | succ k ih =>
    rw [pow_succ]
    exact ker_mul_eq_ker_of_right_normal hT ih

/-- Proposition 2(ii) in its adjoint–operator–power form. -/
theorem normal_ker_adjoint_ker_pow (T : H →L[ℂ] H) (hT : IsStarNormal T) {n : ℕ}
    (hn : 0 < n) :
    T.adjoint.ker = T.ker ∧ T.ker = (T ^ n).ker :=
  ⟨hT.ker_adjoint_eq_ker, (normal_ker_pow T hT hn).symm⟩

/-- Proposition 2(ii) for positive total degree in an operator and its adjoint. -/
theorem normal_ker_mul_adjoint_pow (T : H →L[ℂ] H) (hT : IsStarNormal T) {n m : ℕ}
    (h : 1 ≤ n + m) :
    (T ^ n * T.adjoint ^ m).ker = T.ker := by
  let _ : IsStarNormal T := hT
  have hAdj : IsStarNormal T.adjoint := ContinuousLinearMap.star_eq_adjoint T ▸ inferInstance
  by_cases hn : n = 0
  · subst n
    have hm : 0 < m := by omega
    rw [pow_zero, one_mul, normal_ker_pow _ hAdj hm]
    exact hT.ker_adjoint_eq_ker
  · by_cases hm : m = 0
    · subst m
      simpa only [pow_zero, mul_one] using normal_ker_pow T hT (Nat.pos_of_ne_zero hn)
    · have hRight : (T.adjoint ^ m).ker = T.ker :=
        (normal_ker_pow _ hAdj (Nat.pos_of_ne_zero hm)).trans hT.ker_adjoint_eq_ker
      let _ : IsStarNormal T.adjoint := hAdj
      rw [ker_mul_eq_ker_of_right_normal inferInstance
          ((normal_ker_pow T hT (Nat.pos_of_ne_zero hn)).trans hRight.symm), hRight]

/-- The operator fact used in Lemma 7. An idempotent contraction is self-adjoint. -/
theorem isSelfAdjoint_of_idempotent_contraction (T : H →L[ℂ] H)
    (hIdem : T * T = T) (hNorm : ‖T‖ ≤ 1) : IsSelfAdjoint T := by
  have hAdjNorm : ‖T.adjoint‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using hNorm
  have hApply (x : H) : T (T x) = T x :=
    congrArg (fun A : H →L[ℂ] H ↦ A x) hIdem
  have hEq (x : H) : T.adjoint (T x) = T x := by
    have hle := T.adjoint.le_of_opNorm_le hAdjNorm (T x)
    rw [one_mul] at hle
    have hInner : ⟪T.adjoint (T x), T x⟫_ℂ = ⟪T x, T x⟫_ℂ := by
      rw [T.adjoint_inner_left, hApply]
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hExp := norm_sub_sq (𝕜 := ℂ) (T.adjoint (T x)) (T x)
    rw [hInner, inner_self_eq_norm_sq] at hExp
    have hsq := pow_le_pow_left₀ (norm_nonneg (T.adjoint (T x))) hle 2
    nlinarith
  have he : T = star T * T := by
    ext x
    exact (hEq x).symm
  exact he ▸ IsSelfAdjoint.star_mul_self T

end Mixing
end

/-! ## Mixing.MixingFamilies -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-!
# Equivalent families for mixing

Proposition 3 of arXiv:2604.12915v2.
-/

section

open Filter Set
open scoped Mixing Topology

namespace Mixing

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : G →* (H ≃ₗᵢ[ℂ] H)) (P : Set (Ultrafilter G))

/-- A string of `n+1` factors taken from the family. The recursion starts at one
because an ultrafilter semigroup has no need of an identity for this construction. -/
def ultrafilterProductsSucc (P : Set (Ultrafilter G)) : ℕ → Set (Ultrafilter G)
  | 0 => P
  | n + 1 => {r | ∃ p ∈ ultrafilterProductsSucc P n, ∃ q ∈ P, r = p * q}

/-- The family of all inverse–original pairs, written Δ in the paper. -/
def ultrafilterDelta : Set (Ultrafilter G) :=
  (fun p => inverseUltrafilter p * p) '' P

/-- The unsigned and inverse ultrafilters generate this semigroup. -/
def signedUltrafilterSemigroup : Subsemigroup (Ultrafilter G) :=
  Subsemigroup.closure (P ∪ inverseUltrafilter '' P)

/-- The closure of the set obtained by multiplying the signed semigroup on
both sides by arbitrary ultrafilters. -/
def closedSignedUltrafilterIdeal : Set (Ultrafilter G) :=
  closure {r | ∃ x y z : Ultrafilter G, y ∈ signedUltrafilterSemigroup P ∧ r = x * y * z}

theorem continuous_ultrafilterOperator_wot :
    Continuous (fun p : Ultrafilter G => ContinuousLinearMapWOT.ofCLM (ultrafilterOperator U p)) :=
  continuous_subtype_val.comp (continuous_ultrafilter_extend (weakClosureInclusion U))

theorem isClosed_ultrafilterOperator_eq_zero :
    IsClosed {p | ultrafilterOperator U p = 0} := by
  have h := isClosed_eq (continuous_ultrafilterOperator_wot U) continuous_const
    (g := fun _ => (0 : H →WOT[ℂ] H))
  simpa only [← ContinuousLinearMapWOT.ofCLM_zero,
    ContinuousLinearMapWOT.ofCLM_injective.eq_iff] using h

omit [CompleteSpace H] in
/-- Equation (6), the common kernel of a mixing family is all of the Hilbert space. -/
theorem isUMixing_iff_iInf_ker_eq_top :
    IsUMixing U P ↔ (⨅ p : P, (ultrafilterOperator U p).ker) = ⊤ := by
  rw [iInf_eq_top]
  constructor
  · intro h p
    rw [h p p.property]
    exact LinearMap.ker_zero
  · intro h p hp
    apply ContinuousLinearMap.ext
    intro x
    change x ∈ (ultrafilterOperator U p).ker
    rw [h ⟨p, hp⟩]
    exact Submodule.mem_top

theorem isUMixing_iff_signedUltrafilterSemigroup :
    IsUMixing U P ↔ IsUMixing U (signedUltrafilterSemigroup P) := by
  constructor
  · intro h p hp
    refine Subsemigroup.closure_induction (s := P ∪ inverseUltrafilter '' P)
      (p := fun q _ => ultrafilterOperator U q = 0) ?_ ?_ hp
    · rintro q (hq | ⟨r, hr, rfl⟩)
      · exact h q hq
      · rw [ultrafilterOperator_inverse, h r hr]
        simp
    · intro q r _ _ hq _
      rw [ultrafilterOperator_mul, hq, zero_mul]
  · intro h p hp
    exact h p (Subsemigroup.subset_closure (Or.inl hp))

theorem isUMixing_iff_closedSignedUltrafilterIdeal :
    IsUMixing U P ↔ IsUMixing U (closedSignedUltrafilterIdeal P) := by
  rw [isUMixing_iff_signedUltrafilterSemigroup U P]
  constructor
  · intro h
    apply closure_minimal _ (isClosed_ultrafilterOperator_eq_zero U)
    rintro r ⟨x, y, z, hy, rfl⟩
    change ultrafilterOperator U (x * y * z) = 0
    rw [ultrafilterOperator_mul, ultrafilterOperator_mul, h y hy, mul_zero, zero_mul]
  · intro h p hp
    have hp' : p ∈ closedSignedUltrafilterIdeal P := by
      apply subset_closure
      refine ⟨pure 1, p, pure 1, hp, ?_⟩
      apply Ultrafilter.coe_inj.mp
      ext s
      change (∀ᶠ g in (p : Filter G), g ∈ s) ↔
        ∀ᶠ g in ((pure 1 * p * pure 1 : Ultrafilter G) : Filter G), g ∈ s
      simp [Ultrafilter.eventually_mul]
    exact h p hp'

theorem isUMixing_iff_ultrafilterSemigroup :
    IsUMixing U P ↔ IsUMixing U (Subsemigroup.closure P : Set (Ultrafilter G)) := by
  constructor
  · intro h p hp
    exact (isUMixing_iff_signedUltrafilterSemigroup U P).mp h p
      (Subsemigroup.closure_mono (subset_union_left : P ⊆ P ∪ _) hp)
  · intro h p hp
    exact h p (Subsemigroup.subset_closure hp)

theorem IsUMixing.ultrafilterProductsSucc {U : G →* (H ≃ₗᵢ[ℂ] H)} {P : Set (Ultrafilter G)}
    (h : IsUMixing U P) (n : ℕ) : IsUMixing U (ultrafilterProductsSucc P n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rintro _ ⟨p, hp, q, _, rfl⟩
    rw [ultrafilterOperator_mul, ih p hp, zero_mul]

/-- Repeating the same factor in a nonempty product gives the corresponding positive
power of its ultrafilter operator. -/
theorem exists_ultrafilterProductsSucc_eq_pow {p : Ultrafilter G} (hp : p ∈ P) (n : ℕ) :
    ∃ q ∈ ultrafilterProductsSucc P n, ultrafilterOperator U q = (ultrafilterOperator U p) ^ (n + 1) := by
  induction n with
  | zero => exact ⟨p, hp, (pow_one _).symm⟩
  | succ n ih =>
    obtain ⟨q, hq, hEq⟩ := ih
    refine ⟨q * p, ⟨q, hq, p, hp, rfl⟩, ?_⟩
    rw [ultrafilterOperator_mul, hEq, ← pow_succ]

section Abelian

variable [IsMulCommutative G]

theorem isUMixing_iff_ultrafilterProductsSucc (n : ℕ) :
    IsUMixing U P ↔ IsUMixing U (ultrafilterProductsSucc P n) := by
  constructor
  · intro h
    exact h.ultrafilterProductsSucc n
  · intro h p hp
    obtain ⟨q, hq, hEq⟩ := exists_ultrafilterProductsSucc_eq_pow U P hp n
    have hpow := normal_ker_pow (ultrafilterOperator U p) (ultrafilterOperator_normal U p)
      (Nat.zero_lt_succ n)
    rw [← hEq, h q hq] at hpow
    apply ContinuousLinearMap.ext
    intro x
    change x ∈ (ultrafilterOperator U p).ker
    rw [← hpow]
    rfl

theorem isUMixing_iff_all_ultrafilterProducts :
    IsUMixing U P ↔ ∀ n : ℕ, 0 < n → IsUMixing U (ultrafilterProductsSucc P n) :=
  ⟨fun h n _ => h.ultrafilterProductsSucc n,
    fun h => (isUMixing_iff_ultrafilterProductsSucc U P 1).mpr (h 1 Nat.one_pos)⟩

theorem isUMixing_iff_some_ultrafilterProducts :
    IsUMixing U P ↔ ∃ n : ℕ, 0 < n ∧ IsUMixing U (ultrafilterProductsSucc P n) := by
  constructor
  · intro h
    exact ⟨1, Nat.one_pos, h.ultrafilterProductsSucc 1⟩
  · rintro ⟨n, _, hn⟩
    exact (isUMixing_iff_ultrafilterProductsSucc U P n).mpr hn

end Abelian

theorem isUMixing_iff_ultrafilterDelta :
    IsUMixing U P ↔ IsUMixing U (ultrafilterDelta P) := by
  constructor
  · rintro h _ ⟨p, hp, rfl⟩
    rw [ultrafilterOperator_mul, h p hp, mul_zero]
  · intro h p hp
    have h' := h _ ⟨p, hp, rfl⟩
    rw [ultrafilterOperator_mul, ultrafilterOperator_inverse] at h'
    have hker := ContinuousLinearMap.ker_adjoint_comp_self (ultrafilterOperator U p)
    change ((ultrafilterOperator U p).adjoint * ultrafilterOperator U p).ker = _ at hker
    rw [h'] at hker
    apply ContinuousLinearMap.ext
    intro x
    change x ∈ (ultrafilterOperator U p).ker
    rw [← hker]
    rfl

/-- Proposition 3. Each alternate family gives exactly the original mixing
condition. In the fourth and fifth equivalences, `n+1` is the actual length, so
`0 < n` means that the length is greater than one. -/
theorem proposition3 [IsMulCommutative G] :
    (IsUMixing U P ↔ IsUMixing U (closedSignedUltrafilterIdeal P)) ∧
    (IsUMixing U P ↔ IsUMixing U (signedUltrafilterSemigroup P)) ∧
    (IsUMixing U P ↔ IsUMixing U (Subsemigroup.closure P : Set (Ultrafilter G))) ∧
    (IsUMixing U P ↔ ∀ n : ℕ, 0 < n → IsUMixing U (ultrafilterProductsSucc P n)) ∧
    (IsUMixing U P ↔ ∃ n : ℕ, 0 < n ∧ IsUMixing U (ultrafilterProductsSucc P n)) ∧
    (IsUMixing U P ↔ IsUMixing U (ultrafilterDelta P)) :=
  ⟨isUMixing_iff_closedSignedUltrafilterIdeal U P, isUMixing_iff_signedUltrafilterSemigroup U P,
    isUMixing_iff_ultrafilterSemigroup U P, isUMixing_iff_all_ultrafilterProducts U P,
    isUMixing_iff_some_ultrafilterProducts U P, isUMixing_iff_ultrafilterDelta U P⟩

end Mixing
end

/-! ## Mixing.SpectralDisjointness -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # The dual of ultrafilter mixing -/

section

open Filter Set
open scoped InnerProductSpace Mixing Topology

namespace Mixing

universe u v

variable {G : Type*} [Group G]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A bounded linear map intertwines two unitary actions if it respects every group element. -/
def Intertwines (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : G →* (K ≃ₗᵢ[ℂ] K))
    (J : H →L[ℂ] K) : Prop :=
  ∀ g x, J (U g x) = V g (J x)

/-- Spectral disjointness is vanishing of all bounded linear intertwiners. -/
def SpectrallyDisjoint (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : G →* (K ≃ₗᵢ[ℂ] K)) : Prop :=
  ∀ J : K →L[ℂ] H, Intertwines V U J → J = 0

/-- Intertwining extends from the original action to all ultrafilter operators. -/
theorem Intertwines.ultrafilter {U : G →* (H ≃ₗᵢ[ℂ] H)} {V : G →* (K ≃ₗᵢ[ℂ] K)}
    {J : H →L[ℂ] K} (hJ : Intertwines U V J) (p : Ultrafilter G) (x : H) :
    J (ultrafilterOperator U p x) = ultrafilterOperator V p (J x) := by
  apply ext_inner_left ℂ
  intro y
  rw [← J.adjoint_inner_left]
  apply tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff U p (J.adjoint y) x)
  convert tendsto_ultrafilterOperator_coeff V p y (J x) using 1
  funext g
  rw [J.adjoint_inner_left, hJ g x]

theorem Intertwines.adjoint {U : G →* (H ≃ₗᵢ[ℂ] H)} {V : G →* (K ≃ₗᵢ[ℂ] K)}
    {J : H →L[ℂ] K} (hJ : Intertwines U V J) :
    Intertwines V U J.adjoint := by
  intro g y
  apply ext_inner_left ℂ
  intro x
  have hU : ((U g : H →L[ℂ] H).adjoint) x = U g⁻¹ x := by
    rw [LinearIsometryEquiv.adjoint_eq_symm, map_inv]
    rfl
  have hV : ∀ z, ((V g : K →L[ℂ] K).adjoint) z = V g⁻¹ z := by
    intro z
    rw [LinearIsometryEquiv.adjoint_eq_symm, map_inv]
    rfl
  calc
    ⟪x, J.adjoint (V g y)⟫_ℂ = ⟪J x, V g y⟫_ℂ := J.adjoint_inner_right _ _
    _ = ⟪V g⁻¹ (J x), y⟫_ℂ := by rw [← hV]; exact ((V g : K →L[ℂ] K).adjoint_inner_left _ _).symm
    _ = ⟪J (U g⁻¹ x), y⟫_ℂ := by rw [hJ]
    _ = ⟪U g⁻¹ x, J.adjoint y⟫_ℂ := (J.adjoint_inner_right _ _).symm
    _ = ⟪x, U g (J.adjoint y)⟫_ℂ := by rw [← hU]; exact (U g : H →L[ℂ] H).adjoint_inner_left _ _

theorem SpectrallyDisjoint.symm {U : G →* (H ≃ₗᵢ[ℂ] H)} {V : G →* (K ≃ₗᵢ[ℂ] K)}
    (h : SpectrallyDisjoint U V) : SpectrallyDisjoint V U := by
  intro J hJ
  have he := h _ hJ.adjoint
  simpa only [ContinuousLinearMap.adjoint_adjoint, map_zero] using
    congrArg (ContinuousLinearMap.adjoint (𝕜 := ℂ)) he

variable (U : G →* (H ≃ₗᵢ[ℂ] H)) (P : Set (Ultrafilter G))

/-- The common kernel in equations (6) and (7). -/
noncomputable def mixingSubspace : Submodule ℂ H := ⨅ p : P, (ultrafilterOperator U p).ker

omit [CompleteSpace H] in
theorem mixingSubspace_isClosed : IsClosed (mixingSubspace U P : Set H) := by
  change IsClosed ((⨅ p : P, (ultrafilterOperator U p).ker : Submodule ℂ H) : Set H)
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun p => (ultrafilterOperator U p).isClosed_ker

/-- Equation (7), the family generates the Hilbert space if its images have dense linear span. -/
def IsUGenerated : Prop :=
  (Submodule.span ℂ (⋃ p : P, ((ultrafilterOperator U p).range : Set H))).topologicalClosure = ⊤

theorem isUGenerated_iff [IsMulCommutative G] : IsUGenerated U P ↔ mixingSubspace U P = ⊥ := by
  unfold IsUGenerated mixingSubspace
  rw [← normal_iInf_ker_orthogonal_eq_span _ (fun p : P => ultrafilterOperator_normal U p),
    Submodule.orthogonal_eq_top_iff]

/-- `V` is annihilated relative to `(P,U)` when the kernels of all indices sharing
the same ultrafilter operator on `U` span densely, for each index in `P`. -/
def IsUAnnihilated (V : G →* (K ≃ₗᵢ[ℂ] K)) : Prop :=
  ∀ p : P, (⨆ q : {q : Ultrafilter G // ultrafilterOperator U q = ultrafilterOperator U p},
    (ultrafilterOperator V q).ker).topologicalClosure = ⊤

omit [CompleteSpace H] [CompleteSpace K] in
theorem isUAnnihilated_of_isUMixing {V : G →* (K ≃ₗᵢ[ℂ] K)} (h : IsUMixing V P) :
    IsUAnnihilated U P V := by
  intro p
  apply top_unique
  refine le_trans ?_ (Submodule.le_topologicalClosure _)
  have hle := le_iSup (fun q : {q : Ultrafilter G //
    ultrafilterOperator U q = ultrafilterOperator U p} => (ultrafilterOperator V q).ker) ⟨p, rfl⟩
  change (ultrafilterOperator V p).ker ≤ _ at hle
  rw [h p p.property] at hle
  simpa only [ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero] using hle

/-- Restriction of a unitary group action to an invariant subspace. -/
noncomputable def unitarySubmoduleAction (W : Submodule ℂ H)
    (hW : ∀ g x, x ∈ W → U g x ∈ W) : G →* (W ≃ₗᵢ[ℂ] W) where
  toFun g :=
    { toLinearEquiv :=
        { (U g).toLinearMap.restrict (hW g) with
          invFun := fun x => ⟨U g⁻¹ x, hW g⁻¹ x x.2⟩
          left_inv := fun x => Subtype.ext (show (U g⁻¹ * U g) x = x by
            rw [← map_mul, inv_mul_cancel, map_one]; rfl)
          right_inv := fun x => Subtype.ext (show (U g * U g⁻¹) x = x by
            rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
      norm_map' := fun x => (U g).norm_map x }
  map_one' := by
    ext x
    change U 1 x = (x : H)
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change U (g * h) x = U g (U h x)
    rw [map_mul]
    rfl

omit [CompleteSpace H] in
theorem intertwines_unitarySubmoduleAction (W : Submodule ℂ H)
    (hW : ∀ g x, x ∈ W → U g x ∈ W) :
    Intertwines (unitarySubmoduleAction U W hW) U W.subtypeL :=
  fun _ _ => rfl

/-- The ultrafilter operators commute with the original operators for an abelian group. -/
theorem ultrafilterOperator_commute [IsMulCommutative G] (p : Ultrafilter G) (g : G) (x : H) :
    U g (ultrafilterOperator U p x) = ultrafilterOperator U p (U g x) := by
  apply Intertwines.ultrafilter (J := (U g : H →L[ℂ] H)) (U := U) (V := U) ?_ p x
  intro a y
  change (U g * U a) y = (U a * U g) y
  rw [← map_mul, ← map_mul, mul_comm' g a]

theorem mixingSubspace_invariant [IsMulCommutative G] (g : G) (x : H)
    (hx : x ∈ mixingSubspace U P) : U g x ∈ mixingSubspace U P := by
  simp only [mixingSubspace, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe] at hx ⊢
  intro p
  rw [← ultrafilterOperator_commute U p, hx, map_zero]

theorem mixingSubspace_orthogonal_invariant [IsMulCommutative G] (g : G) (x : H)
    (hx : x ∈ (mixingSubspace U P)ᗮ) : U g x ∈ (mixingSubspace U P)ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have hg : U g (U g⁻¹ y) = y := by
    change (U g * U g⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  calc
    ⟪y, U g x⟫_ℂ = ⟪U g (U g⁻¹ y), U g x⟫_ℂ := by rw [hg]
    _ = ⟪U g⁻¹ y, x⟫_ℂ := (U g).inner_map_map _ _
    _ = 0 := hx _ (mixingSubspace_invariant U P _ _ hy)

variable [IsMulCommutative G]

omit [IsMulCommutative G] in
/-- A map from an annihilated action has image in the common kernel. -/
theorem intertwiner_mem_mixingSubspace {V : G →* (K ≃ₗᵢ[ℂ] K)} {J : K →L[ℂ] H}
    (hJ : Intertwines V U J) (hV : IsUAnnihilated U P V) (x : K) :
    J x ∈ mixingSubspace U P := by
  simp only [mixingSubspace, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  intro p
  let A := (ultrafilterOperator U p).comp J
  have hle : (⨆ q : {q : Ultrafilter G // ultrafilterOperator U q = ultrafilterOperator U p},
    (ultrafilterOperator V q).ker) ≤ A.ker := by
    apply iSup_le
    intro q y hy
    change ultrafilterOperator U p (J y) = 0
    rw [← q.property, ← hJ.ultrafilter q, show ultrafilterOperator V q y = 0 from hy, map_zero]
  have ht := Submodule.topologicalClosure_minimal _ hle A.isClosed_ker
  rw [hV p] at ht
  exact ht (Submodule.mem_top (x := x))

/-- Theorem 3.1, (iii) implies (i). -/
theorem spectrallyDisjoint_of_isUGenerated_of_isUAnnihilated
    {V : G →* (K ≃ₗᵢ[ℂ] K)} (hU : IsUGenerated U P) (hV : IsUAnnihilated U P V) :
    SpectrallyDisjoint U V := by
  intro J hJ
  apply ContinuousLinearMap.ext
  intro x
  have hx := intertwiner_mem_mixingSubspace U P hJ hV x
  rw [(isUGenerated_iff U P).mp hU, Submodule.mem_bot] at hx
  exact hx

/-- Theorem 3.1, (ii) implies (iii). The restricted action on the common
kernel is itself a mixing action, and its inclusion is an intertwiner. -/
theorem isUGenerated_of_spectrallyDisjoint_all_mixing
    (h : ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (V : G →* (K ≃ₗᵢ[ℂ] K)), IsUMixing V P → SpectrallyDisjoint U V) :
    IsUGenerated U P := by
  let W := mixingSubspace U P
  let _ : CompleteSpace W := (mixingSubspace_isClosed U P).completeSpace_coe
  let V := unitarySubmoduleAction U W (mixingSubspace_invariant U P)
  have hJ : Intertwines V U W.subtypeL :=
    intertwines_unitarySubmoduleAction U W (mixingSubspace_invariant U P)
  have hV : IsUMixing V P := by
    intro p hp
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change W.subtypeL (ultrafilterOperator V p x) = 0
    rw [hJ.ultrafilter]
    have hx := x.property
    simp only [W, mixingSubspace, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe] at hx
    exact hx ⟨p, hp⟩
  have hz := @h W _ _ _ V hV W.subtypeL hJ
  rw [isUGenerated_iff]
  apply le_antisymm _ bot_le
  intro x hx
  exact congrArg (fun J : W →L[ℂ] H => J ⟨x, hx⟩) hz

/-- Theorem 3.1. The generation criterion is equivalent to disjointness from
every annihilated action and to disjointness from every mixing action. -/
theorem theorem3_1 :
    (IsUGenerated U P ↔
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (V : G →* (K ≃ₗᵢ[ℂ] K)), IsUAnnihilated U P V → SpectrallyDisjoint U V) ∧
    (IsUGenerated U P ↔
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (V : G →* (K ≃ₗᵢ[ℂ] K)), IsUMixing V P → SpectrallyDisjoint U V) := by
  constructor
  · constructor
    · exact fun h _ _ _ _ _ hV => spectrallyDisjoint_of_isUGenerated_of_isUAnnihilated U P h hV
    · intro h
      apply isUGenerated_of_spectrallyDisjoint_all_mixing U P
      intro K _ _ _ V hV
      exact @h K _ _ _ V (isUAnnihilated_of_isUMixing U P hV)
  · constructor
    · exact fun h _ _ _ _ _ hV =>
        spectrallyDisjoint_of_isUGenerated_of_isUAnnihilated U P h (isUAnnihilated_of_isUMixing U P hV)
    · exact isUGenerated_of_spectrallyDisjoint_all_mixing U P

/-- Corollary 3, also the Hilbert-space equivalence behind Theorem 1.3(i).
Apply this to the mean-zero Koopman representation to test operator mixing
using disjointness from every generated action. -/
theorem corollary3 :
    IsUMixing U P ↔
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (V : G →* (K ≃ₗᵢ[ℂ] K)), IsUGenerated V P → SpectrallyDisjoint U V := by
  constructor
  · intro h K _ _ _ V hV
    exact (spectrallyDisjoint_of_isUGenerated_of_isUAnnihilated V P hV
      (isUAnnihilated_of_isUMixing V P h)).symm
  · intro h
    let W := (mixingSubspace U P)ᗮ
    let _ : CompleteSpace W := (Submodule.isClosed_orthogonal _).completeSpace_coe
    let V := unitarySubmoduleAction U W (mixingSubspace_orthogonal_invariant U P)
    have hJ : Intertwines V U W.subtypeL :=
      intertwines_unitarySubmoduleAction U W (mixingSubspace_orthogonal_invariant U P)
    have hV : IsUGenerated V P := by
      rw [isUGenerated_iff]
      apply le_antisymm _ bot_le
      intro x hx
      have hx' : (x : H) ∈ mixingSubspace U P := by
        simp only [mixingSubspace, Submodule.mem_iInf, LinearMap.mem_ker,
          ContinuousLinearMap.coe_coe] at hx ⊢
        intro p
        change ultrafilterOperator U p (W.subtypeL x) = 0
        rw [← hJ.ultrafilter p x, hx, map_zero]
      rw [Submodule.mem_bot]
      apply Subtype.ext
      exact (Submodule.disjoint_def.mp (mixingSubspace U P).orthogonal_disjoint) x hx' x.property
    have hz := @h W _ _ _ V hV W.subtypeL hJ
    have hW : (mixingSubspace U P)ᗮ = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      exact congrArg (fun J : W →L[ℂ] H => J ⟨x, hx⟩) hz
    rw [isUMixing_iff_iInf_ker_eq_top]
    change mixingSubspace U P = ⊤
    have heq := congrArg Submodule.orthogonal hW
    rwa [Submodule.orthogonal_orthogonal_eq_closure, Submodule.bot_orthogonal_eq_top,
      (mixingSubspace_isClosed U P).submodule_topologicalClosure_eq] at heq

end Mixing
end

/-! ## Mixing.StrongMixing -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # Strong mixing and its spectral disjointness criterion -/

section

open Filter Set
open scoped Mixing Topology

namespace Mixing

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- The free ultrafilters, written `G*` in the paper. -/
def freeUltrafilters (G : Type*) : Set (Ultrafilter G) := {p | (p : Filter G) ≤ cofinite}

/-- The weak coefficients converge to zero along every sequence escaping finite sets. -/
def IsStronglyMixing : Prop :=
  ∀ g : ℕ → G, Tendsto g atTop cofinite → ∀ x y : H,
    Tendsto (fun n => inner ℂ x (U (g n) y)) atTop (𝓝 0)

/-- Testing a cofinite limit on sequences escaping finite sets. -/
theorem tendsto_cofinite_iff_forall_escaping_sequences {G X : Type*} [TopologicalSpace X]
    (f : G → X) (x : X) :
    Tendsto f cofinite (𝓝 x) ↔ ∀ g : ℕ → G, Tendsto g atTop cofinite →
      Tendsto (f ∘ g) atTop (𝓝 x) := by
  constructor
  · intro h g hg
    exact h.comp hg
  · intro h
    by_contra hn
    obtain ⟨S, hS, hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
    have hInf : {g | f g ∉ S}.Infinite := frequently_cofinite_iff_infinite.mp hbad
    let e := Set.Infinite.natEmbedding _ hInf
    let g : ℕ → G := fun n => (e n : G)
    have hg : Function.Injective g := Subtype.val_injective.comp e.injective
    have hlim := h g (Nat.cofinite_eq_atTop ▸ hg.tendsto_cofinite)
    have hEv : ∀ᶠ n in atTop, f (g n) ∈ S := hlim.eventually hS
    obtain ⟨n, hn⟩ := hEv.exists
    exact (e n).property hn

theorem isStronglyMixing_iff_isUMixing_free :
    IsStronglyMixing U ↔ IsUMixing U (freeUltrafilters G) := by
  constructor
  · intro h p hp
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    have hC := (tendsto_cofinite_iff_forall_escaping_sequences
      (fun g => inner ℂ x (U g y)) 0).mpr fun g hg => h g hg x y
    simpa only [zero_apply, inner_zero_right] using
      tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff U p x y) (hC.mono_left hp)
  · intro h g hg x y
    have hC : Tendsto (fun a => inner ℂ x (U a y)) cofinite (𝓝 0) := by
      apply (Filter.tendsto_iff_ultrafilter _ _ _).mpr
      intro p hp
      have hlim := tendsto_ultrafilterOperator_coeff U p x y
      rw [h p hp, zero_apply, inner_zero_right] at hlim
      exact hlim
    exact hC.comp hg

/-- The iterates `Δ^n` in Proposition 6(i). -/
def ultrafilterDeltaIterate (P : Set (Ultrafilter G)) : ℕ → Set (Ultrafilter G)
  | 0 => P
  | n + 1 => ultrafilterDelta (ultrafilterDeltaIterate P n)

/-- Proposition 6(i), strong mixing can be tested using any iterate of Δ. -/
theorem isStronglyMixing_iff_isUMixing_deltaIterate (n : ℕ) :
    IsStronglyMixing U ↔ IsUMixing U (ultrafilterDeltaIterate (freeUltrafilters G) n) := by
  induction n with
  | zero => exact isStronglyMixing_iff_isUMixing_free U
  | succ n ih => exact ih.trans (isUMixing_iff_ultrafilterDelta U _)

variable [IsMulCommutative G]

/-- Proposition 6(ii), strong mixing can be tested on products of any fixed
positive number `n+1` of free ultrafilters. -/
theorem isStronglyMixing_iff_isUMixing_freeProducts (n : ℕ) :
    IsStronglyMixing U ↔ IsUMixing U (ultrafilterProductsSucc (freeUltrafilters G) n) :=
  (isStronglyMixing_iff_isUMixing_free U).trans (isUMixing_iff_ultrafilterProductsSucc U _ n)

universe u

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable (U₁ : G →* (H₁ ≃ₗᵢ[ℂ] H₁))

/-- Corollary 5(i). Generation by the free ultrafilters is equivalent to
spectral disjointness from all strongly mixing actions. -/
theorem generated_free_iff_spectrallyDisjoint_all_stronglyMixing :
    IsUGenerated U₁ (freeUltrafilters G) ↔
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (V : G →* (K ≃ₗᵢ[ℂ] K)), IsStronglyMixing V → SpectrallyDisjoint U₁ V := by
  constructor
  · intro h K _ _ _ V hV
    have hd := (theorem3_1 U₁ (freeUltrafilters G)).2.mp h
    exact @hd K _ _ _ V ((isStronglyMixing_iff_isUMixing_free V).mp hV)
  · intro h
    apply (theorem3_1 U₁ (freeUltrafilters G)).2.mpr
    intro K _ _ _ V hV
    exact @h K _ _ _ V ((isStronglyMixing_iff_isUMixing_free V).mpr hV)

omit [IsMulCommutative G] in
/-- Corollary 5(ii). An injective ultrafilter operator is a sufficient condition
for disjointness from every action mixing along that ultrafilter. -/
theorem spectrallyDisjoint_of_ultrafilterOperator_injective {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : G →* (K ≃ₗᵢ[ℂ] K)) (p : Ultrafilter G)
    (hU : Function.Injective (ultrafilterOperator U p)) (hV : ultrafilterOperator V p = 0) :
    SpectrallyDisjoint U V := by
  intro J hJ
  apply ContinuousLinearMap.ext
  intro x
  apply hU
  rw [← hJ.ultrafilter, hV, zero_apply, map_zero, zero_apply, map_zero]

end Mixing
end

/-! ## Mixing.System -/

section

namespace Mixing

open MeasureTheory

/-- A probability-preserving action, with the probability space left explicit. -/
structure System (G X : Type*) [Group G] [MeasurableSpace X] where
  measure : Measure X
  probability : IsProbabilityMeasure measure
  act : G → X → X
  act_one : act 1 = id
  act_mul : ∀ g h, act (g * h) = act g ∘ act h
  preserves : ∀ g, MeasurePreserving (act g) measure measure

attribute [instance] System.probability

variable {G X Y Z W : Type*} [Group G]
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]

namespace System

/-- The diagonal action on two probability-preserving systems. -/
def prodAct (S : System G X) (T : System G Y) (g : G) : X × Y → X × Y :=
  Prod.map (S.act g) (T.act g)

@[simp]
theorem prodAct_one (S : System G X) (T : System G Y) : S.prodAct T 1 = id := by
  ext <;> simp [prodAct, S.act_one, T.act_one]

theorem prodAct_mul (S : System G X) (T : System G Y) (g h : G) :
    S.prodAct T (g * h) = S.prodAct T g ∘ S.prodAct T h := by
  ext <;> simp [prodAct, S.act_mul, T.act_mul]

end System

/-- A factor map intertwines the two actions and pushes forward the probability measure. -/
structure FactorMap (S : System G X) (T : System G Y) where
  toFun : X → Y
  preserves : MeasurePreserving toFun S.measure T.measure
  equivariant : ∀ g, toFun ∘ S.act g = T.act g ∘ toFun

/-- An invariant probability measure with the displayed marginals, as in Section 2.2. -/
structure IsJoining (S : System G X) (T : System G Y) (joining : Measure (X × Y)) : Prop where
  probability : IsProbabilityMeasure joining
  fst : MeasurePreserving Prod.fst joining S.measure
  snd : MeasurePreserving Prod.snd joining T.measure
  invariant : ∀ g, MeasurePreserving (S.prodAct T g) joining joining

/-- Disjointness of probability-preserving systems. -/
def Disjoint (S : System G X) (T : System G Y) : Prop :=
  ∀ joining, IsJoining S T joining → joining = S.measure.prod T.measure

theorem product_isJoining (S : System G X) (T : System G Y) :
    IsJoining S T (S.measure.prod T.measure) where
  probability := inferInstance
  fst := measurePreserving_fst
  snd := measurePreserving_snd
  invariant g := (S.preserves g).prod (T.preserves g)

/-- The independent product system. -/
noncomputable def System.prod (S : System G X) (T : System G Y) : System G (X × Y) where
  measure := S.measure.prod T.measure
  probability := inferInstance
  act := S.prodAct T
  act_one := S.prodAct_one T
  act_mul := S.prodAct_mul T
  preserves := (product_isJoining S T).invariant

/-- Composition of factor maps. -/
def FactorMap.comp {R : System G X} {S : System G Y} {T : System G Z}
    (f : FactorMap S T) (k : FactorMap R S) : FactorMap R T where
  toFun := f.toFun ∘ k.toFun
  preserves := f.preserves.comp k.preserves
  equivariant g := by
    rw [Function.comp_assoc, k.equivariant g, ← Function.comp_assoc, f.equivariant g,
      Function.comp_assoc]

/-- Independent products of factor maps between product systems. -/
noncomputable def FactorMap.prod {S : System G X} {T : System G Y} {S' : System G Z} {T' : System G W}
    (f : FactorMap S S') (k : FactorMap T T') : FactorMap (S.prod T) (S'.prod T') where
  toFun := Prod.map f.toFun k.toFun
  preserves := f.preserves.prod k.preserves
  equivariant g := by
    funext x
    exact Prod.ext (congrFun (f.equivariant g) x.1) (congrFun (k.equivariant g) x.2)

namespace IsJoining

variable {S : System G X} {T : System G Y} {joining : Measure (X × Y)}

/-- A joining defines a system on the product space. -/
def system (h : IsJoining S T joining) : System G (X × Y) where
  measure := joining
  probability := h.probability
  act := S.prodAct T
  act_one := S.prodAct_one T
  act_mul := S.prodAct_mul T
  preserves := h.invariant

/-- The first coordinate of a joining is a factor. -/
def fstFactor (h : IsJoining S T joining) : FactorMap h.system S where
  toFun := Prod.fst
  preserves := h.fst
  equivariant _ := rfl

/-- The second coordinate of a joining is a factor. -/
def sndFactor (h : IsJoining S T joining) : FactorMap h.system T where
  toFun := Prod.snd
  preserves := h.snd
  equivariant _ := rfl

/-- Pushing a joining forward by factor maps gives a joining of the factors. -/
theorem map (h : IsJoining S T joining) {S' : System G Z} {T' : System G W}
    (f : FactorMap S S') (k : FactorMap T T') :
    IsJoining S' T' (joining.map (Prod.map f.toFun k.toFun)) := by
  let π := Prod.map f.toFun k.toFun
  have hπ : Measurable π := f.preserves.measurable.prodMap k.preserves.measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 h.probability, ⟨measurable_fst, ?_⟩,
    ⟨measurable_snd, ?_⟩, fun g ↦ ⟨(S'.preserves g).measurable.prodMap
      (T'.preserves g).measurable, ?_⟩⟩
  · rw [Measure.map_map measurable_fst hπ]
    exact ((f.preserves).comp h.fst).map_eq
  · rw [Measure.map_map measurable_snd hπ]
    exact ((k.preserves).comp h.snd).map_eq
  · have haction : Measurable (S'.prodAct T' g) :=
      (S'.preserves g).measurable.prodMap (T'.preserves g).measurable
    have hcommute : S'.prodAct T' g ∘ π = π ∘ S.prodAct T g := by
      funext x
      exact Prod.ext (congrFun (f.equivariant g).symm x.1)
        (congrFun (k.equivariant g).symm x.2)
    rw [Measure.map_map haction hπ, hcommute, ← Measure.map_map hπ (h.invariant g).measurable,
      (h.invariant g).map_eq]

end IsJoining

/-- The graph measure of a factor map joins the extension with the factor. -/
theorem FactorMap.graph_isJoining {S : System G X} {T : System G Y} (f : FactorMap S T) :
    IsJoining S T (S.measure.map fun x ↦ (x, f.toFun x)) := by
  let π : X → X × Y := fun x ↦ (x, f.toFun x)
  have hπ : Measurable π := measurable_id.prodMk f.preserves.measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 S.probability, ⟨measurable_fst, ?_⟩,
    ⟨measurable_snd, ?_⟩, fun g ↦ ⟨(S.preserves g).measurable.prodMap
      (T.preserves g).measurable, ?_⟩⟩
  · rw [Measure.map_map measurable_fst hπ]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hπ]
    exact f.preserves.map_eq
  · have haction : Measurable (S.prodAct T g) :=
      (S.preserves g).measurable.prodMap (T.preserves g).measurable
    have hcommute : S.prodAct T g ∘ π = π ∘ S.act g := by
      funext x
      exact Prod.ext rfl (congrFun (f.equivariant g).symm x)
    rw [Measure.map_map haction hπ, hcommute, ← Measure.map_map hπ (S.preserves g).measurable,
      (S.preserves g).map_eq]

end Mixing
end

/-! ## Mixing.Koopman -/

section

noncomputable section

namespace Mixing

open MeasureTheory Filter
open scoped Topology

universe u

variable {G Y : Type*} {X : Type u} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]

private theorem pullback_congr {μ : Measure X} {ν : Measure Y} {a b : X → Y}
    (ha : MeasurePreserving a μ ν) (hb : MeasurePreserving b μ ν) (hab : a = b)
    (f : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving a ha f = Lp.compMeasurePreserving b hb f := by
  subst b
  rfl

/-- Koopman pullback is composition by the action in the paper's convention. -/
def System.koopman (S : System G X) (g : G) : Lp ℂ 2 S.measure ≃ₗᵢ[ℂ] Lp ℂ 2 S.measure where
  __ := Lp.compMeasurePreservingₗᵢ ℂ (S.act g) (S.preserves g)
  invFun := Lp.compMeasurePreserving (E := ℂ) (p := 2) (S.act g⁻¹) (S.preserves g⁻¹)
  left_inv x := by
    change Lp.compMeasurePreserving _ (S.preserves g⁻¹)
      (Lp.compMeasurePreserving _ (S.preserves g) x) = x
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact (pullback_congr _ (MeasurePreserving.id S.measure)
      (by rw [← S.act_mul, mul_inv_cancel, S.act_one]) x).trans
      (Lp.compMeasurePreserving_id_apply x)
  right_inv x := by
    change Lp.compMeasurePreserving _ (S.preserves g)
      (Lp.compMeasurePreserving _ (S.preserves g⁻¹) x) = x
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact (pullback_congr _ (MeasurePreserving.id S.measure)
      (by rw [← S.act_mul, inv_mul_cancel, S.act_one]) x).trans
      (Lp.compMeasurePreserving_id_apply x)

/-- The unitary Koopman representation on the full complex L² space. -/
def System.koopmanRep (S : System G X) : G →* (Lp ℂ 2 S.measure ≃ₗᵢ[ℂ] Lp ℂ 2 S.measure) where
  toFun := S.koopman
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    change Lp.compMeasurePreserving _ (S.preserves 1) x = x
    calc
      _ = Lp.compMeasurePreserving id (MeasurePreserving.id S.measure) x :=
        pullback_congr _ _ S.act_one x
      _ = x := Lp.compMeasurePreserving_id_apply x
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    change Lp.compMeasurePreserving _ (S.preserves (g * h)) x =
      Lp.compMeasurePreserving _ (S.preserves g) (Lp.compMeasurePreserving _ (S.preserves h) x)
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact pullback_congr _ _ (by rw [mul_comm g h, S.act_mul]) x

/-- The vector represented by the constant function one. -/
def constantOne (μ : Measure X) [IsFiniteMeasure μ] : Lp ℂ 2 μ :=
  Lp.const 2 μ 1

/-- Orthogonal complement of the constants on the complex L² space. -/
def meanZero (μ : Measure X) [IsFiniteMeasure μ] : Submodule ℂ (Lp ℂ 2 μ) :=
  (ℂ ∙ constantOne μ)ᗮ

instance meanZero_completeSpace (μ : Measure X) [IsFiniteMeasure μ] :
    CompleteSpace (meanZero μ) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

theorem inner_constantOne_left (μ : Measure X) [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) :
    inner ℂ (constantOne μ) f = ∫ x, f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := μ) (1 : ℂ)] with x hx
  change constantOne μ x = _ at hx
  rw [hx]
  simp [RCLike.inner_apply]

/-- The orthogonal complement of constants is exactly the space of mean-zero functions. -/
theorem mem_meanZero_iff_integral (μ : Measure X) [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) :
    f ∈ meanZero μ ↔ ∫ x, f x ∂μ = 0 := by
  rw [meanZero, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_constantOne_left]

@[simp]
theorem inner_constantOne_self (μ : Measure X) [IsProbabilityMeasure μ] :
    inner ℂ (constantOne μ) (constantOne μ) = 1 := by
  rw [inner_constantOne_left, constantOne,
    integral_congr_ae (Lp.coeFn_const (p := 2) (μ := μ) (1 : ℂ))]
  simp

/-- Subtract the mean of an L² function on a probability space. -/
def center (μ : Measure X) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) : meanZero μ :=
  ⟨f - inner ℂ (constantOne μ) f • constantOne μ, by
    rw [meanZero, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      inner_smul_right, inner_constantOne_self, mul_one, sub_self]⟩

theorem eq_center_add (μ : Measure X) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    f = (center μ f : Lp ℂ 2 μ) + inner ℂ (constantOne μ) f • constantOne μ := by
  change f = f - _ + _
  exact (sub_add_cancel _ _).symm

theorem System.koopman_constantOne (S : System G X) (g : G) :
    S.koopman g (constantOne S.measure) = constantOne S.measure := by
  change Lp.compMeasurePreserving _ (S.preserves g) _ = _
  apply Lp.ext
  have hone := Lp.coeFn_const (p := 2) (μ := S.measure) (1 : ℂ)
  exact (Lp.coeFn_compMeasurePreserving _ _).trans
    (((S.preserves g).quasiMeasurePreserving.ae_eq_comp hone).trans hone.symm)

theorem System.koopman_mem_meanZero (S : System G X) (g : G) {f : Lp ℂ 2 S.measure}
    (hf : f ∈ meanZero S.measure) : S.koopman g f ∈ meanZero S.measure := by
  rw [meanZero, Submodule.mem_orthogonal_singleton_iff_inner_right] at hf ⊢
  rw [← S.koopman_constantOne g, (S.koopman g).inner_map_map]
  exact hf

/-- The Koopman equivalence restricted to the mean-zero subspace. -/
def System.koopmanZero (S : System G X) (g : G) :
    meanZero S.measure ≃ₗᵢ[ℂ] meanZero S.measure where
  toFun f := ⟨S.koopman g f, S.koopman_mem_meanZero g f.property⟩
  invFun f := ⟨S.koopman g⁻¹ f, S.koopman_mem_meanZero g⁻¹ f.property⟩
  left_inv f := by
    apply Subtype.ext
    change (S.koopmanRep g⁻¹ * S.koopmanRep g) (f : Lp ℂ 2 S.measure) = ↑f
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv f := by
    apply Subtype.ext
    change (S.koopmanRep g * S.koopmanRep g⁻¹) (f : Lp ℂ 2 S.measure) = ↑f
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  map_add' f h := Subtype.ext (map_add (S.koopman g) (f : Lp ℂ 2 S.measure) h)
  map_smul' c f := Subtype.ext (map_smul (S.koopman g) c (f : Lp ℂ 2 S.measure))
  norm_map' f := (S.koopman g).norm_map (f : Lp ℂ 2 S.measure)

/-- The Koopman representation on the complex mean-zero L² space. -/
def System.koopmanZeroRep (S : System G X) : G →* (meanZero S.measure ≃ₗᵢ[ℂ] meanZero S.measure) where
  toFun := S.koopmanZero
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro f
    apply Subtype.ext
    change S.koopmanRep 1 _ = _
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro f
    apply Subtype.ext
    change S.koopmanRep (g * h) _ = S.koopmanRep g (S.koopmanRep h _)
    rw [map_mul]
    rfl

/-- The U-mixing condition on the mean-zero Koopman representation. -/
def System.IsUMixing (S : System G X) (P : Set (Ultrafilter G)) : Prop :=
  Mixing.IsUMixing S.koopmanZeroRep P

theorem System.koopman_coeff_eq (S : System G X) (g : G) (f h : Lp ℂ 2 S.measure) :
    inner ℂ f (S.koopmanRep g h) =
      inner ℂ (center S.measure f) (S.koopmanZeroRep g (center S.measure h)) +
        star (inner ℂ (constantOne S.measure) f) * inner ℂ (constantOne S.measure) h := by
  let f₀ := center S.measure f
  let h₀ := center S.measure h
  let c := constantOne S.measure
  have hf : inner ℂ (f₀ : Lp ℂ 2 S.measure) c = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp f₀.property
  have hh : inner ℂ c (S.koopman g h₀) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (S.koopman_mem_meanZero g h₀.property)
  have hfc := eq_center_add S.measure f
  have hhc := eq_center_add S.measure h
  change inner ℂ (center S.measure f : Lp ℂ 2 S.measure) (constantOne S.measure) = 0 at hf
  change inner ℂ (constantOne S.measure)
    (S.koopman g (center S.measure h : Lp ℂ 2 S.measure)) = 0 at hh
  change inner ℂ f (S.koopman g h) =
    inner ℂ (f₀ : Lp ℂ 2 S.measure) (S.koopman g h₀) + star (inner ℂ c f) * inner ℂ c h
  conv_lhs =>
    rw [hfc, hhc]
  simp only [map_add, map_smul, S.koopman_constantOne, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, hf, hh, inner_constantOne_self,
    mul_zero, mul_one, zero_add, add_zero]
  rw [mul_comm (inner ℂ (constantOne S.measure) h)]
  rfl

/-- U-mixing is convergence of all Koopman correlations to their independent values. -/
theorem System.isUMixing_iff_lp_correlations (S : System G X) (P : Set (Ultrafilter G)) :
    S.IsUMixing P ↔ ∀ p ∈ P, ∀ f h : Lp ℂ 2 S.measure,
      Tendsto (fun g ↦ inner ℂ f (S.koopmanRep g h)) (p : Filter G)
        (𝓝 (star (∫ x, f x ∂S.measure) * (∫ x, h x ∂S.measure))) := by
  constructor
  · intro hmix p hp f h
    have hlim := tendsto_ultrafilterOperator_coeff S.koopmanZeroRep p
      (center S.measure f) (center S.measure h)
    rw [hmix p hp, zero_apply, inner_zero_right] at hlim
    simpa only [S.koopman_coeff_eq, inner_constantOne_left, zero_add] using
      hlim.add_const (star (∫ x, f x ∂S.measure) * (∫ x, h x ∂S.measure))
  · intro hmix p hp
    apply ContinuousLinearMap.ext
    intro h
    apply ext_inner_left ℂ
    intro f
    have hlim := hmix p hp (f : Lp ℂ 2 S.measure) (h : Lp ℂ 2 S.measure)
    rw [(mem_meanZero_iff_integral _ _).mp f.property,
      (mem_meanZero_iff_integral _ _).mp h.property, star_zero, zero_mul] at hlim
    rw [zero_apply, inner_zero_right]
    exact tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff S.koopmanZeroRep p f h) hlim

variable {S : System G X} {T : System G Y}

/-- Isometric pullback on L² induced by a factor map. -/
def FactorMap.pullback (f : FactorMap S T) : Lp ℂ 2 T.measure →ₗᵢ[ℂ] Lp ℂ 2 S.measure :=
  Lp.compMeasurePreservingₗᵢ ℂ f.toFun f.preserves

theorem FactorMap.pullback_one (f : FactorMap S T) :
    f.pullback (constantOne T.measure) = constantOne S.measure := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ f.preserves).trans
    ((f.preserves.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_const (p := 2) (μ := T.measure) (1 : ℂ))).trans
      (Lp.coeFn_const (p := 2) (μ := S.measure) (1 : ℂ)).symm)

theorem FactorMap.pullback_mem_meanZero (f : FactorMap S T) (x : meanZero T.measure) :
    f.pullback x ∈ meanZero S.measure := by
  rw [meanZero, Submodule.mem_orthogonal_singleton_iff_inner_right, ← f.pullback_one,
    f.pullback.inner_map_map]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property

theorem FactorMap.pullback_koopman (f : FactorMap S T) (g : G) (x : Lp ℂ 2 T.measure) :
    f.pullback (T.koopmanRep g x) = S.koopmanRep g (f.pullback x) := by
  change Lp.compMeasurePreserving f.toFun f.preserves
      (Lp.compMeasurePreserving _ (T.preserves g) x) =
    Lp.compMeasurePreserving _ (S.preserves g) (Lp.compMeasurePreserving f.toFun f.preserves x)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  exact pullback_congr _ _ (f.equivariant g).symm x

theorem FactorMap.intertwines_pullback (f : FactorMap S T) :
    Intertwines T.koopmanRep S.koopmanRep f.pullback.toContinuousLinearMap :=
  f.pullback_koopman

/-- Pullback on the mean-zero L² spaces of a factor map. -/
def FactorMap.pullbackZero (f : FactorMap S T) : meanZero T.measure →L[ℂ] meanZero S.measure :=
  (f.pullback.toContinuousLinearMap.comp (meanZero T.measure).subtypeL).codRestrict
    (meanZero S.measure) f.pullback_mem_meanZero

theorem FactorMap.intertwines_pullbackZero (f : FactorMap S T) :
    Intertwines T.koopmanZeroRep S.koopmanZeroRep f.pullbackZero :=
  fun g x ↦ Subtype.ext (f.pullback_koopman g x)

/-- The equivalence of Theorem 1.3(i) and its mean-zero Koopman form of (iii). -/
theorem theorem1_3_i_iii (S : System G X) (P : Set (Ultrafilter G)) :
    S.IsUMixing P ↔
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (V : G →* (K ≃ₗᵢ[ℂ] K)), IsUGenerated V P →
        SpectrallyDisjoint S.koopmanZeroRep V :=
  corollary3 S.koopmanZeroRep P

end Mixing
end
end

/-! ## Witness.Operator -/

/-! The exact weak limit. We use multiplicative notation for the discrete
group of integers to match the representation theory library. Koopman
pullback has positive time, with no inversion. -/
section
noncomputable section
namespace Witness
open Filter MeasureTheory Mixing
open scoped InnerProductSpace Topology

abbrev ZZ := Multiplicative ℤ
def step : ZZ := Multiplicative.ofAdd 1
def atTime (n : ℕ) : ZZ := Multiplicative.ofAdd n
def times (S : Set ℕ) : Filter ZZ := cofinite ⊓ principal (atTime '' S)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev Rep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  ZZ →* (H ≃ₗᵢ[ℂ] H)

def average (U : Rep H) (x : H) : H :=
  (5/8 : ℂ) • x + (3/16 : ℂ) • (U step x + U step⁻¹ x)

def Equation14 (U : Rep H) (V : H ≃ₗᵢ[ℂ] H) (S : Set ℕ) : Prop :=
  ∀ x y : H, Tendsto (fun n => ⟪x,U n y⟫_ℂ) (times S) (𝓝 ⟪x,V (average U y)⟫_ℂ)

theorem average_lower (U : Rep H) (x : H) :
    ‖x‖ / 4 ≤ ‖average U x‖ := by
  have h₁ : ‖(5/8:ℂ)‖ = 5/8 := by norm_num [norm_div]
  have h₂ : ‖(3/16:ℂ)‖ = 3/16 := by norm_num [norm_div]
  have h := norm_sub_le (average U x) ((3/16:ℂ) • (U step x + U step⁻¹ x))
  have h₃ := norm_add_le (U step x) (U step⁻¹ x)
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h₃
  have he : average U x - (3/16:ℂ) • (U step x + U step⁻¹ x) = (5/8:ℂ) • x :=
    add_sub_cancel_right _ _
  rw [he,norm_smul,norm_smul,h₁,h₂] at h
  linarith

theorem average_injective (U : Rep H) : Function.Injective (average U) := by
  intro x y h
  have e : average U (x-y) = 0 := by
    have a : average U (x-y) = average U x - average U y := by
      simp only [average,map_sub,smul_sub,smul_add]
      abel
    rw [a,h,sub_self]
  have a := average_lower U (x-y)
  rw [e,norm_zero] at a
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
end Witness
end
end

/-! ## Witness.Bohr -/

/-! A linear test forces arbitrarily close returns for any character. -/
section
noncomputable section
namespace Witness

theorem ColorReturns.character {S : Set ℕ} (h : ColorReturns S) {z : ℂ} (hz : ‖z‖ = 1)
    (B : ℕ) {ε : ℝ} (he : 0 < ε) : ∃ n ∈ S, B < n ∧ ‖z^n-1‖ < ε := by
  classical
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  obtain ⟨D,_,hf,hD⟩ := (isCompact_sphere (0 : ℂ) 1).finite_cover_balls (half_pos he)
  have aux (a : ℤ) : ∃ d : D, dist (z ^ a) d.val < ε/2 := by
    have hz' : z ^ a ∈ Metric.sphere (0:ℂ) 1 := by
      simp [norm_zpow,hz]
    obtain ⟨d,hd,hx⟩ := Set.mem_iUnion₂.mp (hD hz')
    exact ⟨⟨d,hd⟩,hx⟩
  choose c hc using aux
  let _ := hf.fintype
  let e := Fintype.equivFin D
  obtain ⟨n,hn',hB,a,ha⟩ := h (k := 1) (fun _ => id) (fun _ => .var) (fun i => e (c i)) B
  have eq : c (a + n) = c a := e.injective (ha 0)
  have ht := hc (a+n)
  rw [eq] at ht
  have hdist := dist_triangle_right (z^(a+n)) (z^a) (c a).val
  have heq : dist (z ^ (a+(n:ℤ))) (z^a) = ‖z^n-1‖ := by
    rw [dist_eq_norm,zpow_add₀ hn,zpow_natCast,← mul_sub_one, norm_mul,norm_zpow,hz,one_zpow,one_mul]
  rw [heq] at hdist
  exact ⟨n,hn',hB,by linarith [hc a]⟩
end Witness
end
end

/-! ## Witness.Strong -/

/-! Strong limits along one set and rigidity along its doubles. -/
section
noncomputable section
namespace Witness
open Filter
open scoped Topology

def via (S : Set ℕ) : Filter ℕ := atTop ⊓ principal S
theorem via_iff {S : Set ℕ} {P : ℕ → Prop} :
    (∀ᶠ n in via S, P n) ↔ ∃ B, ∀ n ≥ B, n ∈ S → P n :=
  mem_inf_principal.trans eventually_atTop

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : Set ℕ} {U : Rep H} {V : H ≃ₗᵢ[ℂ] H}

def StrongFlip (U : Rep H) (V : H ≃ₗᵢ[ℂ] H) (S : Set ℕ) : Prop :=
  ∀ x, Tendsto (fun n => U (atTime n) x) (via S) (𝓝 (V x))

def RigidDoubles (U : Rep H) (S : Set ℕ) : Prop :=
  ∀ x, Tendsto (fun n => U (atTime (2*n)) x) (via S) (𝓝 x)

def Eigen (U : Rep H) (x : H) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ U step x = z • x

theorem atTime_add (n m : ℕ) : atTime (n+m) = atTime n * atTime m := by
  unfold atTime
  rw [Nat.cast_add]
  rfl

theorem powers_scalar {z : ℂ} {x : H} (h : U step x = z • x) (n : ℕ) :
    U (atTime n) x = z^n • x := by
  induction n with
  | zero => rw [show atTime 0 = 1 by rfl,map_one,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [atTime_add,map_mul]
    change U (atTime n) (U step x) = _
    rw [h,map_smul,ih,smul_smul,pow_succ']

theorem StrongFlip.doubles (h : StrongFlip U V S) (hv : Function.Involutive V) :
    RigidDoubles U S := by
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp (h x) _ (half_pos he),
    Metric.tendsto_nhds.mp (h (V x)) _ (half_pos he)] with n hx hy
  rw [hv] at hy
  rw [two_mul,atTime_add,map_mul]
  let u := U (atTime n)
  change dist (u (u x)) x < ε
  apply lt_of_le_of_lt (dist_triangle _ (u (V x)) _)
  rw [u.isometry.dist_eq]
  exact (add_lt_add hx hy).trans_eq (add_halves ε)

theorem StrongFlip.fixed (h : StrongFlip U V S) (hc : ColorReturns S) {x : H}
    (he : Eigen U x) : V x = x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨z,hz,hu⟩ := he
  by_contra hne
  have hδ := half_pos (dist_pos.mpr hne)
  have hxp := norm_pos_iff.mpr hx
  obtain ⟨B,hB⟩ := via_iff.mp (Metric.tendsto_nhds.mp (h x) _ hδ)
  obtain ⟨n,hn,hn',he⟩ := hc.character hz B (div_pos hδ hxp)
  have hb := hB n hn'.le hn
  have ht : dist (U (atTime n) x) x < dist (V x) x / 2 := by
    rw [powers_scalar hu,dist_eq_norm,show z^n • x - x = (z^n-1) • x by rw [sub_smul,one_smul],norm_smul]
    exact (lt_div_iff₀ hxp).mp he
  have heq := dist_triangle (V x) (U (atTime n) x) x
  rw [dist_comm (V x) (U (atTime n) x)] at heq
  linarith
end Witness
end
end

/-! ## Witness.Dynamics -/

/-! From one measurable invertible map to the integer action.
The direction is pullback by the positive iterate, not the inverse. -/
section
noncomputable section
namespace Witness
open MeasureTheory Mixing Filter
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev Dyn (X : Type*) [MeasurableSpace X] := Mixing.System ZZ X

def ofMap (μ : Measure X) [IsProbabilityMeasure μ] (f : X ≃ᵐ X)
    (hf : MeasurePreserving f μ μ) : Dyn X where
  measure := μ
  probability := inferInstance
  act g := (f.toEquiv ^ g.toAdd : Equiv.Perm X)
  act_one := by
    change ⇑(f.toEquiv ^ (0 : ℤ) : Equiv.Perm X) = _
    rw [zpow_zero]
    rfl
  act_mul g h := by
    change ⇑(f.toEquiv ^ (g.toAdd + h.toAdd) : Equiv.Perm X) = _
    rw [zpow_add]
    rfl
  preserves g := by
    cases g.toAdd with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast,zpow_natCast,Equiv.Perm.coe_pow]
      exact hf.iterate n
    | negSucc n =>
      rw [zpow_negSucc,← inv_pow,Equiv.Perm.coe_pow]
      exact (hf.symm f).iterate _

theorem ofMap_step (μ : Measure X) [IsProbabilityMeasure μ] (f : X ≃ᵐ X)
    (hf : MeasurePreserving f μ μ) : (ofMap μ f hf).act step = f := by
  change ⇑(f.toEquiv ^ (1 : ℤ) : Equiv.Perm X) = _
  rw [zpow_one]
  rfl

def advance (T : Dyn X) (n : ℕ) := T.act (atTime n)

theorem advance_zero (T : Dyn X) : advance T 0 = id := T.act_one

theorem advance_add (T : Dyn X) (n m : ℕ) (x : X) :
    advance T (n+m) x = advance T n (advance T m x) := by
  simp only [advance,atTime_add,T.act_mul,Function.comp_apply]

theorem advance_succ (T : Dyn X) (n : ℕ) (x : X) :
    advance T (n+1) x = T.act step (advance T n x) := by
  rw [Nat.add_comm,advance_add]
  rfl

theorem undo (T : Dyn X) (g : ZZ) (x : X) : T.act g⁻¹ (T.act g x) = x := by
  change (T.act g⁻¹ ∘ T.act g) x = _
  rw [← T.act_mul,inv_mul_cancel,T.act_one]
  rfl

def skewMap [AddCommGroup Y] [MeasurableAdd₂ Y] [MeasurableNeg Y]
    (T : Dyn X) (c : X → Y) (hc : Measurable c) : X × Y ≃ᵐ X × Y where
  toFun p := (T.act step p.1, c p.1 + p.2)
  invFun p := (T.act step⁻¹ p.1, -c (T.act step⁻¹ p.1) + p.2)
  left_inv p := by simp [undo]
  right_inv p := by
    have h := undo T step⁻¹ p.1
    rw [inv_inv] at h
    simp [h]
  measurable_toFun := ((T.preserves step).measurable.comp measurable_fst).prodMk
    ((hc.comp measurable_fst).add measurable_snd)
  measurable_invFun := by
    have h : Measurable (fun p : X × Y => T.act step⁻¹ p.1) :=
      (T.preserves step⁻¹).measurable.comp measurable_fst
    exact h.prodMk ((hc.comp h).neg.add measurable_snd)

variable [AddCommGroup Y] [MeasurableAdd₂ Y] [MeasurableNeg Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]

theorem skew_measure (T : Dyn X) {c : X → Y} (hc : Measurable c) :
    MeasurePreserving (skewMap T c hc) (T.measure.prod ν) (T.measure.prod ν) :=
  (T.preserves step).skew_product (g := fun x y => c x + y)
    ((hc.comp measurable_fst).add measurable_snd)
    (.of_forall fun x => (measurePreserving_add_left ν (c x)).map_eq)

def skew (T : Dyn X) {c : X → Y} (hc : Measurable c) : Dyn (X × Y) :=
  ofMap _ _ (skew_measure ν T hc)

theorem skew_step (T : Dyn X) {c : X → Y} (hc : Measurable c) (p : X × Y) :
    (skew ν T hc).act step p = (T.act step p.1,c p.1 + p.2) := by
  rw [skew,ofMap_step]
  rfl

structure Avoids (T : Dyn X) (S : Set ℕ) (η : ℝ) (A : Set X) : Prop where
  measurable : MeasurableSet A
  large : 1/2 - η < T.measure.real A
  empty : ∀ n ∈ S, A ∩ advance T n ⁻¹' A = ∅

end Witness
end
end

/-! ## Witness.Degree -/

/-! Set-polynomials using disjoint finite differences. The parameter s
lists forbidden indices, so no global tail reindexing is needed. -/
section
namespace Witness
open Finset
abbrev Block := Finset ℕ
abbrev MapB (G : Type) := Block → G

variable {G : Type} [AddCommGroup G]
def jump (D : Block) (p : MapB G) : MapB G := fun E => p (D ∪ E) - p E

def Deg (s : Block) : ℕ → MapB G → Prop
  | 0, p => ∀ E, Disjoint E s → p E = p ∅
  | d+1, p => ∀ D, Disjoint D s → Deg (s ∪ D) d (jump D p)

namespace Deg
variable {s t : Block} {d e : ℕ} {p q : MapB G}

theorem const (x : G) : Deg s d (fun _ => x) := by
  induction d generalizing s x with
  | zero => exact fun _ _ => rfl
  | succ d ih => exact fun _ _ => ih _

theorem congr (h : Deg s d p) (eq : ∀ E, Disjoint E s → p E = q E) : Deg s d q := by
  induction d generalizing p q s with
  | zero =>
    intro E hE
    rw [← eq E hE, ← eq ∅ (by simp), h E hE]
  | succ d ih =>
    intro D hD
    refine ih (h D hD) ?_
    intro E hE
    have hd := (disjoint_union_right.mp hE).1
    simp only [jump, eq E hd, eq (D ∪ E) (disjoint_union_left.mpr ⟨hD, hd⟩)]

theorem tail (h : Deg s d p) (ht : s ⊆ t) : Deg t d p := by
  induction d generalizing s t p with
  | zero => exact fun E hE => h E (hE.mono_right ht)
  | succ d ih =>
    exact fun D hD => ih (h D (hD.mono_right ht)) (union_subset_union ht (Subset.refl _))

theorem add (h : Deg s d p) (k : Deg s d q) : Deg s d (p + q) := by
  induction d generalizing p q s with
  | zero =>
    intro E hE
    simp only [Pi.add_apply, h E hE, k E hE]
  | succ d ih =>
    intro D hD
    refine (ih (h D hD) (k D hD)).congr ?_
    intro E _
    simp only [jump, Pi.add_apply]
    abel

theorem sub (h : Deg s d p) (k : Deg s d q) : Deg s d (p - q) := by
  induction d generalizing p q s with
  | zero =>
    intro E hE
    simp only [Pi.sub_apply, h E hE, k E hE]
  | succ d ih =>
    intro D hD
    refine (ih (h D hD) (k D hD)).congr ?_
    intro E _
    simp only [jump, Pi.sub_apply]
    abel

theorem raise (h : Deg s d p) : Deg s (d+1) p := by
  induction d generalizing s p with
  | zero =>
    intro D hD
    refine (Deg.const (0 : G)).congr ?_
    intro E hE
    have hd := (disjoint_union_right.mp hE).1
    simp [jump, h E hd, h (D ∪ E) (disjoint_union_left.mpr ⟨hD, hd⟩)]
  | succ d ih => exact fun D hD => ih (h D hD)

theorem mono (h : Deg s d p) (he : d ≤ e) : Deg s e p := by
  induction he with
  | refl => exact h
  | step _ ih => exact ih.raise

theorem translate (h : Deg s d p) {D : Block} (hD : Disjoint D s) :
    Deg (s ∪ D) d (fun E => p (D ∪ E)) := by
  cases d with
  | zero =>
    intro E hE
    have hd := (disjoint_union_right.mp hE).1
    dsimp only
    rw [union_empty, h (D ∪ E) (disjoint_union_left.mpr ⟨hD, hd⟩), h D hD]
  | succ d =>
    refine ((h D hD).raise.add (h.tail (subset_union_left))).congr ?_
    intro E _
    exact sub_add_cancel _ _

theorem map {H : Type} [AddCommGroup H] (h : Deg s d p) (f : G →+ H) :
    Deg s d (fun E => f (p E)) := by
  induction d generalizing s p with
  | zero => exact fun E hE => congrArg f (h E hE)
  | succ d ih =>
    intro D hD
    refine (ih (h D hD)).congr ?_
    intro E _
    exact map_sub _ _ _

end Deg
end Witness
end

/-! ## Witness.DegreeAlgebra -/

section
namespace Witness
open Finset

variable {A : Type} [CommRing A] {s : Block} {d e : ℕ} {p q : MapB A}

theorem Deg.mul (hp : Deg s d p) (hq : Deg s e q) : Deg s (d+e) (p * q) := by
  induction d generalizing s p q e with
  | zero =>
    rw [zero_add]
    refine (hq.map (AddMonoidHom.mulLeft (p ∅))).congr ?_
    intro E hE
    change p ∅ * q E = p E * q E
    rw [hp E hE]
  | succ d ih =>
    induction e generalizing s p q with
    | zero =>
      rw [add_zero]
      refine (hp.map (AddMonoidHom.mulRight (q ∅))).congr ?_
      intro E hE
      change p E * q ∅ = p E * q E
      rw [hq E hE]
    | succ e je =>
      intro D hD
      have u := ih (hp D hD) (hq.translate hD)
      have v := je (hp.tail subset_union_left) (hq D hD)
      rw [Nat.add_succ, ← Nat.succ_add] at u
      refine (u.add v).congr ?_
      intro E _
      simp only [jump, Pi.add_apply, Pi.mul_apply]
      ring

theorem Deg.sum {G : Type} [AddCommGroup G] (a : ℕ → G) :
    Deg ∅ 1 (fun E => ∑ i ∈ E, a i) := by
  intro D _ E he
  have hd : Disjoint D E := (disjoint_union_right.mp he).2.symm
  simp [jump, sum_union hd]

structure Blocks where
  run : Block → Block
  empty : run ∅ = ∅
  union : ∀ D E, run (D ∪ E) = run D ∪ run E
  disj : ∀ {D E}, Disjoint D E → Disjoint (run D) (run E)
  pos : ∀ {D}, D.Nonempty → (run D).Nonempty

instance : CoeFun Blocks (fun _ => Block → Block) := ⟨Blocks.run⟩

def Blocks.id : Blocks := ⟨fun E => E, rfl, fun _ _ => rfl, fun h => h, fun h => h⟩

def Blocks.comp (b c : Blocks) : Blocks where
  run E := b (c E)
  empty := by rw [c.empty, b.empty]
  union D E := by rw [c.union, b.union]
  disj h := b.disj (c.disj h)
  pos h := b.pos (c.pos h)

theorem Deg.blocks {G : Type} [AddCommGroup G] {p : MapB G} (b : Blocks)
    (h : Deg (b s) d p) : Deg s d (fun E => p (b E)) := by
  induction d generalizing s p with
  | zero =>
    intro E he
    simpa only [b.empty] using (h (b E) (b.disj he))
  | succ d ih =>
    intro D hD
    have r := h (b D) (b.disj hD)
    rw [← b.union] at r
    refine (ih r).congr ?_
    intro E _
    simp only [jump,b.union]

theorem Deg.restrict {G : Type} [AddCommGroup G] {p : MapB G} (h : Deg ∅ d p)
    (b : Blocks) : Deg ∅ d (fun E => p (b E)) :=
  Deg.blocks b (by rw [b.empty]; exact h)

end Witness
end

/-! ## Witness.Labels -/

/-! Difference labels in a commutative group. A small error may have
many certificates; we need only the triangle inequality for certificates. -/
section
noncomputable section
namespace Witness
open Finset

structure Gauge (L : Type) [AddCommGroup L] where
  ok : L → ℝ → Prop
  zero : ok 0 0
  mono : ∀ {x a b}, ok x a → a ≤ b → ok x b
  add : ∀ {x y a b}, ok x a → ok y b → ok (x + y) (a+b)

variable {L : Type} [AddCommGroup L]

def Rich (g : Gauge L) (l : ℕ → L) : Prop :=
  ∀ (v : L) (δ : ℝ), 0 < δ → ∀ s : Block, ∃ i ∉ s, g.ok (l i - v) δ

def lab (l : ℕ → L) (D : Block) := ∑ i ∈ D, l i

def Graphs (g : Gauge L) : Prop :=
  ∀ (v : L) (δ : ℝ), 0 < δ → ∀ (C : Type) [Finite C] [Nonempty C],
    ∃ (m : ℕ) (w : ℕ → L), ∀ z : ℕ → C,
      ∃ i j : ℕ, i < j ∧ j ≤ m ∧ z i = z j ∧ g.ok (w j - w i - v) δ

variable {g : Gauge L} {l : ℕ → L}

theorem lab_union {D E : Block} (hd : Disjoint D E) :
    lab l (D ∪ E) = lab l D + lab l E := sum_union hd

theorem increment {x y z : L} {j : ℕ} {ε : ℝ} {D E : Block} (hd : Disjoint D E)
    (h : g.ok (lab l D - (y-x)) (j * ε)) (h' : g.ok (lab l E - (z-y)) ε) :
    g.ok (lab l (D ∪ E) - (z-x)) ((↑(j+1 : ℕ)) * ε) := by
  rw [lab_union hd, show lab l D + lab l E - (z-x) =
      (lab l D - (y-x)) + (lab l E - (z-y)) by abel, Nat.cast_add_one, add_mul, one_mul]
  exact g.add h h'

def RightBlock (g : Gauge L) (l : ℕ → L) (s : Block) (v : L) (δ : ℝ) (E : Block) : Prop :=
  E.Nonempty ∧ Disjoint E s ∧ g.ok (lab l E - v) δ

namespace PET
variable {G : Type} [AddCommGroup G] {C : Type}
def MonoAt (P : Set (MapB G)) (c : G → C) (x : G) (E : Block) : Prop :=
  ∀ p ∈ P, c (x + p E) = c x

def Hit (g : Gauge L) (l : ℕ → L) (P : Set (MapB G)) (s : Block) (v : L)
    (δ : ℝ) (c : G → C) (x : G) (t : Block) : Prop :=
  ∃ E ⊆ t, RightBlock g l s v δ E ∧ MonoAt P c x E

def Finds (g : Gauge L) (l : ℕ → L) (P : Set (MapB G)) (s : Block) : Prop :=
  ∀ (v : L) (δ : ℝ), 0 < δ → ∀ (C : Type) [Finite C] [Nonempty C],
    ∃ (t : Block), s ⊆ t ∧ ∃ X : Set G, X.Finite ∧ ∀ c : G → C,
      ∃ x ∈ X, Hit g l P s v δ c x t

end PET
end Witness
end
end

/-! ## Witness.Rich -/

/-! Rich labels survive vanishing, stage-dependent error. -/
section
noncomputable section
namespace Witness
open Finset
variable {L : Type} [AddCommGroup L] {g : Gauge L} {l m : ℕ → L}

theorem Rich.perturb (h : Rich g l)
    (hm : ∀ i : ℕ, g.ok (m i - l i) (1/(i + 1 : ℝ))) : Rich g m := by
  intro v δ hd s
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt (half_pos hd)
  obtain ⟨i,hi,ho⟩ := h v (δ/2) (half_pos hd) (s ∪ range N)
  have hn : N ≤ i := Nat.le_of_not_gt (fun e => hi (mem_union_right _ (mem_range.mpr e)))
  refine ⟨i,fun h => hi (mem_union_left _ h),?_⟩
  have a := g.add (hm i) ho
  rw [sub_add_sub_cancel] at a
  have hle : 1/(i+1 : ℝ) ≤ 1/(N+1 : ℝ) := by
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  exact g.mono a (by linarith)

end Witness
end
end

/-! ## Witness.Streams -/

/-! Infinite disjoint block sequences, viewed as maps on finite sets. -/
section
noncomputable section
namespace Witness
open Finset
open scoped Function

def Blocks.ofSeq (b : ℕ → Block) (hn : ∀ i, (b i).Nonempty) (hd : Pairwise (Disjoint on b)) :
    Blocks where
  run E := E.biUnion b
  empty := by simp
  union D E := by
    ext x
    simp only [mem_biUnion,mem_union]
    constructor
    · rintro ⟨i,hi|hi,hx⟩
      · exact .inl ⟨i,hi,hx⟩
      · exact .inr ⟨i,hi,hx⟩
    · rintro (⟨i,hi,hx⟩|⟨i,hi,hx⟩)
      · exact ⟨i,.inl hi,hx⟩
      · exact ⟨i,.inr hi,hx⟩
  disj := by
    intro D E h
    rw [disjoint_biUnion_left]
    intro i hi
    rw [disjoint_biUnion_right]
    exact fun j hj => hd (fun e => disjoint_left.mp h hi (e.symm ▸ hj))
  pos := by
    rintro D ⟨i,hi⟩
    exact biUnion_nonempty.mpr ⟨i,hi,hn i⟩

theorem block_stream {P : ℕ → Block → Block → Prop}
    (h : ∀ (j : ℕ) (D : Block), ∃ E : Block, E.Nonempty ∧ Disjoint E D ∧ P j D E) :
    ∃ b : Blocks, ∀ j, P j (b (range j)) (b {j}) := by
  classical
  choose f hf using h
  let t : ℕ → Block := Nat.rec ∅ (fun i D => D ∪ f i D)
  let b := fun i => f i (t i)
  have ht (j : ℕ) : (range j).biUnion b = t j := by
    induction j with
    | zero => simp [t]
    | succ j ih =>
      rw [range_add_one,biUnion_insert,ih,union_comm]
  have hh (i j : ℕ) (hij : i < j) : Disjoint (b i) (b j) := by
    have hi : b i ⊆ t j := by
      rw [← ht]
      exact subset_biUnion_of_mem b (mem_range.mpr hij)
    exact (hf j (t j)).2.1.symm.mono_left hi
  have hd : Pairwise (Disjoint on b) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact hh i j hl
    · exact (hh j i hl).symm
  refine ⟨Blocks.ofSeq b (fun i => (hf i (t i)).1) hd,?_⟩
  intro j
  change P j ((range j).biUnion b) (({j} : Block).biUnion b)
  rw [ht,singleton_biUnion]
  exact (hf j (t j)).2.2

variable {L : Type} [AddCommGroup L]

def regroup (b : Blocks) (l : ℕ → L) (i : ℕ) : L := lab l (b {i})

theorem regroup_lab (b : Blocks) (l : ℕ → L) (E : Block) :
    lab (regroup b l) E = lab l (b E) := by
  induction E using Finset.induction_on with
  | empty => simp [lab,b.empty]
  | @insert i E hi ih =>
    rw [← singleton_union,lab_union (by simpa),b.union,lab_union (b.disj (by simpa)), ih]
    simp [lab,regroup]

theorem Blocks.mono (b : Blocks) {D E : Block} (h : D ⊆ E) : b D ⊆ b E := by
  have a := b.union D E
  rw [union_eq_right.mpr h] at a
  exact union_eq_right.mp a.symm
end Witness
end
end

/-! ## Witness.Near -/

/-! A finite conjunction of phase tests at zero, with a common tolerance. -/
section
noncomputable section
namespace Witness
abbrev Phase := ℤ → ℝ

theorem rnd_bound (x : ℝ) : -(1 / 2 : ℝ) < x - rnd x ∧ x - rnd x ≤ 1/2 := by
  unfold rnd
  rw [Int.cast_neg]
  constructor <;> linarith [Int.floor_le (1/2 - x), Int.lt_floor_add_one (1/2 - x)]

theorem rnd_int (m : ℤ) : rnd (m : ℝ) = m := by
  unfold rnd
  rw [Int.floor_sub_intCast]
  norm_num

def Near (P : ℤ → Prop) : Prop :=
  ∃ H : Set Phase, H.Finite ∧ (∀ f ∈ H, Centered f) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℤ, (∀ f ∈ H, |f n - rnd (f n)| < δ) → P n

namespace Near
variable {P Q : ℤ → Prop}
theorem always (h : ∀ n, P n) : Near P :=
  ⟨∅, Set.finite_empty, by simp, 1, one_pos, fun n _ => h n⟩

theorem mono (h : Near P) (f : ∀ n, P n → Q n) : Near Q := by
  obtain ⟨s, hs, ht, δ, hp, h⟩ := h
  exact ⟨s, hs, ht, δ, hp, fun n hn => f n (h n hn)⟩

theorem and (h : Near P) (k : Near Q) : Near (fun n => P n ∧ Q n) := by
  obtain ⟨s, hs, ht, δ, hp, h⟩ := h
  obtain ⟨t, he, hu, ε, hq, k⟩ := k
  exact ⟨s ∪ t, hs.union he, fun f hf => hf.elim (ht f) (hu f), min δ ε,
    lt_min hp hq, fun n hn =>
     ⟨h n fun g hg => (hn g (.inl hg)).trans_le (min_le_left _ _),
      k n fun g hg => (hn g (.inr hg)).trans_le (min_le_right _ _)⟩⟩

theorem test {f : Phase} (h : Centered f) {δ : ℝ} (hp : 0 < δ) :
    Near fun n => |f n - rnd (f n)| < δ :=
  ⟨{f}, Set.finite_singleton _, by simpa, δ, hp, fun n hn => hn f rfl⟩

theorem all {ι : Type} {s : Set ι} (hs : s.Finite) {P : ι → ℤ → Prop}
    (h : ∀ i ∈ s, Near (P i)) : Near (fun n => ∀ i ∈ s, P i n) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact always (by simp)
  | @insert a s ha hs ih =>
    have h' := (h a (Set.mem_insert _ _)).and (ih (fun i hi => h i (.inr hi)))
    exact h'.mono fun n hn i hi => hi.elim (fun e => e.symm ▸ hn.1) (hn.2 i)

end Near

/-- A finite-valued choice of functions, under finitely many phase tests. -/
def Fits (C : Phase → Prop) (f : Phase) : Prop :=
  ∃ s : Set Phase, s.Finite ∧ (∀ g ∈ s, C g) ∧ Near (fun n => ∃ g ∈ s, g n = f n)

namespace Fits
variable {C D E : Phase → Prop} {f g : Phase}

theorem one (h : C f) : Fits C f :=
  ⟨{f}, Set.finite_singleton _, by simpa, Near.always fun _ => ⟨f, rfl, rfl⟩⟩

theorem pair (hf : Fits C f) (hg : Fits D g) (op : ℝ → ℝ → ℝ)
    (hc : ∀ p q, C p → D q → E (fun n => op (p n) (q n))) :
    Fits E (fun n => op (f n) (g n)) := by
  obtain ⟨s, hs, ht, he⟩ := hf
  obtain ⟨t, hu, hv, hw⟩ := hg
  let u := fun (p q : Phase) (n : ℤ) => op (p n) (q n)
  refine ⟨Set.image2 u s t, hs.image2 u hu, ?_, (he.and hw).mono ?_⟩
  · rintro _ ⟨p, hp, q, hq, rfl⟩
    exact hc p q (ht p hp) (hv q hq)
  · rintro n ⟨⟨p, hp, e⟩, q, hq, e'⟩
    exact ⟨u p q, ⟨p, hp, q, hq, rfl⟩, congrArg₂ op e e'⟩

theorem bind (hf : Fits C f) (op : ℝ → ℝ)
    (hc : ∀ p, C p → Fits D (fun n => op (p n))) : Fits D (fun n => op (f n)) := by
  classical
  obtain ⟨s, hs, ht, he⟩ := hf
  have hp := fun (p : s) => hc p.val (ht p.val p.property)
  unfold Fits at hp
  choose t hfin hgood hnear using hp
  let _ := hs.fintype
  refine ⟨⋃ p, t p, Set.finite_iUnion hfin, ?_, ?_⟩
  · intro g hg
    obtain ⟨p, h⟩ := Set.mem_iUnion.mp hg
    exact hgood p g h
  · have a := Near.all (Set.finite_univ (α := s))
      (P := fun p n => ∃ r ∈ t p, r n = op (p.val n)) (fun p _ => hnear p)
    refine (he.and a).mono ?_
    rintro n ⟨⟨p,hp,e⟩,h⟩
    obtain ⟨r,hr,er⟩ := h ⟨p,hp⟩ trivial
    exact ⟨r, Set.mem_iUnion.mpr ⟨⟨p,hp⟩, hr⟩, er.trans (congrArg op e)⟩
end Fits
end Witness
end
end

/-! ## Witness.Ultra -/

/-! One free ultrafilter serves all stages. The entries in a germ
may depend on the stage; a finite color is constant on a large set. -/
section
noncomputable section
namespace Witness
open Filter

abbrev horizon : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
abbrev Far (A : Type) := Germ horizon A
theorem horizon_le : horizon ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)

theorem lift_palette {A C : Type} [Finite C] (c : A → C) :
    ∃ d : Far A → C, ∀ f : ℕ → A, ∀ᶠ j in horizon, c (f j) = d f := by
  have aux (x : Far A) : ∃ k, Germ.LiftPred (fun a => c a = k) x := by
    refine Germ.inductionOn x ?_
    intro f
    have h : ∃ᶠ j in horizon, ∃ k, c (f j) = k :=
      (Eventually.of_forall fun j => ⟨_, rfl⟩).frequently
    obtain ⟨k,hk⟩ := frequently_exists.mp h
    exact ⟨k, Germ.liftPred_coe.mpr ((Ultrafilter.frequently_iff_eventually (f := Ultrafilter.of (atTop : Filter ℕ))).mp hk)⟩
  choose d hd using aux
  exact ⟨d,fun f => Germ.liftPred_coe.mp (hd f)⟩

theorem round_nearest {x : ℝ} (m : ℤ) : |x - rnd x| ≤ |x - m| := by
  obtain ⟨hl,hu⟩ := rnd_bound x
  rcases lt_trichotomy m (rnd x) with h | h | h
  · have h' : (m : ℝ)+1 ≤ rnd x := by exact_mod_cast h
    exact (abs_le.mpr ⟨by linarith,hu⟩).trans (le_trans (by linarith) (le_abs_self _))
  · rw [h]
  · have h' : (rnd x : ℝ)+1 ≤ m := by exact_mod_cast h
    exact (abs_le.mpr ⟨by linarith,hu⟩).trans (le_trans (by linarith) (neg_le_abs _))

def CloseZ (ε : ℝ) (x : Far ℝ) : Prop :=
  Germ.LiftPred (fun a : ℝ => |a - rnd a| < ε) x

theorem CloseZ.zero {ε : ℝ} (he : 0 < ε) : CloseZ ε 0 := by
  change CloseZ ε (Germ.ofFun (fun _ : ℕ => (0 : ℝ)))
  have h : rnd 0 = 0 := by simpa using rnd_int 0
  exact Germ.liftPred_coe.mpr (Eventually.of_forall (by simp [h,he]))

theorem CloseZ.mono {a b : ℝ} {x : Far ℝ} (h : CloseZ a x) (hle : a ≤ b) :
    CloseZ b x := by
  induction x using Germ.inductionOn with
  | h f =>
    exact Germ.liftPred_coe.mpr ((Germ.liftPred_coe.mp h).mono (fun _ hx => lt_of_lt_of_le hx hle))

theorem CloseZ.add {a b : ℝ} {x y : Far ℝ} (h : CloseZ a x) (k : CloseZ b y) :
    CloseZ (a+b) (x+y) := by
  induction x, y using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_add]
    refine Germ.liftPred_coe.mpr ?_
    filter_upwards [Germ.liftPred_coe.mp h,Germ.liftPred_coe.mp k] with i hi hj
    change |f i - rnd (f i)| < a at hi
    change |g i - rnd (g i)| < b at hj
    refine (round_nearest (rnd (f i) + rnd (g i))).trans_lt ?_
    simp only [Pi.add_apply,Int.cast_add]
    rw [show f i + g i - (↑(rnd (f i)) + ↑(rnd (g i))) =
          (f i - rnd (f i)) + (g i - rnd (g i)) by ring]
    exact (abs_add_le _ _).trans_lt (add_lt_add hi hj)

end Witness
end
end

/-! ## Witness.Pivot -/

/-! Exhaustion induction. A tag of index d stands for a *bound* d+1,
and a leading term modulo degree d, not necessarily an actual leading
term. Thus loss of degree or merger of classes never causes problems. -/
section
namespace Witness.PET
open Finset
variable {G : Type} [AddCommGroup G]

abbrev Tag (G : Type) := ℕ × MapB G
def Carries (s : Block) (a : Tag G) (p : MapB G) : Prop :=
  p ∅ = 0 ∧ Deg s (a.1+1) p ∧ Deg s a.1 (p - a.2)

def Covers (s : Block) (w : Multiset (Tag G)) (P : Set (MapB G)) : Prop :=
  ∀ p ∈ P, ∃ a ∈ w, Carries s a p

def shift (u p : MapB G) (D : Block) : MapB G := fun F => p (D ∪ F) - p D - u F
def move (u : MapB G) (a : Tag G) : Tag G := (a.1, a.2 - u)
abbrev weight (w : Multiset (Tag G)) := w.map Prod.fst

variable {s t D : Block} {u p : MapB G} {a b : Tag G} {P : Set (MapB G)}
  {w : Multiset (Tag G)}

theorem Covers.pivot (h : Covers s w P) (hne : P.Nonempty) :
    ∃ u : MapB G, ∃ b ∈ w, Carries s b u ∧
      ∀ p ∈ P, ∀ a ∈ w, Carries s a p → b.1 ≤ a.1 := by
  classical
  have he : ∃ d : ℕ, ∃ p ∈ P, ∃ a ∈ w, Carries s a p ∧ a.1 = d := by
    obtain ⟨p,hp⟩ := hne
    obtain ⟨a,ha,ht⟩ := h p hp
    exact ⟨_,p,hp,a,ha,ht,rfl⟩
  obtain ⟨p,_,a,ha,hap,e⟩ := Nat.find_spec he
  refine ⟨p,a,ha,hap,?_⟩
  intro q hq c hc hqc
  rw [e]
  exact Nat.find_min' he ⟨q,hq,c,hc,hqc,rfl⟩

theorem shift_zero (hu : u ∅ = 0) : shift u p D ∅ = 0 := by simp [shift,hu]

theorem mixed (ht : s ⊆ t) (hD : D ⊆ t) (hd : Disjoint D s)
    (h : Carries s a p) :
    Deg t a.1 (fun F => p (D ∪ F) - p D - p F) := by
  have hx := (h.2.1 D hd).tail (union_subset ht hD)
  refine (hx.sub (Deg.const (p D))).congr ?_
  intro E _
  simp only [Pi.sub_apply,jump]
  abel

theorem shift_other (ht : s ⊆ t) (hD : D ⊆ t) (hd : Disjoint D s)
    (hu : Carries s b u) (h : Carries s a p) (hle : b.1 ≤ a.1) :
    Carries t (move u a) (shift u p D) := by
  refine ⟨shift_zero hu.1, ?_, ?_⟩
  · have hh := (h.2.1.translate hd).tail (union_subset ht hD)
    exact (hh.sub (Deg.const (p D))).sub ((hu.2.1.tail ht).mono (Nat.succ_le_succ hle))
  · refine ((mixed ht hD hd h).add (h.2.2.tail ht)).congr ?_
    intro E _
    simp only [Pi.add_apply,Pi.sub_apply,move,shift]
    abel

theorem shift_pivot (ht : s ⊆ t) (hD : D ⊆ t) (hd : Disjoint D s)
    (hu : Carries s a u) (h : Carries s a p) :
    Deg t a.1 (shift u p D) := by
  refine ((mixed ht hD hd h).add ((h.2.2.sub hu.2.2).tail ht)).congr ?_
  intro E _
  simp only [Pi.add_apply,Pi.sub_apply,shift]
  abel

theorem lighter (w : Multiset (Tag G)) (b : Tag G) (u : MapB G) (v : Multiset (Tag G))
    (h : ∀ a ∈ v, a.1 < b.1) :
    Multiset.IsDershowitzMannaLT (weight (w.map (move u) + v)) (weight (b ::ₘ w)) := by
  refine ⟨weight w,weight v,{b.1},Multiset.singleton_ne_zero _,?_,?_,?_⟩
  · simp only [weight,Multiset.map_add,Multiset.map_map]
    rfl
  · simp [weight,add_comm]
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hy
    exact ⟨_,Multiset.mem_singleton_self _, h a ha⟩

end Witness.PET
end

/-! ## Witness.Exhaust -/

/-! The same pivot works for every finite set of old indices. -/
section
namespace Witness.PET
open Finset

variable {G : Type} [AddCommGroup G] {s : Block} {w : Multiset (Tag G)} {P : Set (MapB G)}

theorem exhaust (hP : P.Finite) (hne : P.Nonempty) (h : Covers s w P) :
    ∃ u : MapB G, ∀ t : Block, s ⊆ t →
      ∃ v : Multiset (Tag G), Multiset.IsDershowitzMannaLT (weight v) (weight w) ∧
      ∃ Q : Set (MapB G), Q.Finite ∧ Covers t v Q ∧
      ∀ p ∈ P, ∀ D ⊆ t, Disjoint D s →
        shift u p D ∈ Q ∨ ∀ E, Disjoint E t → shift u p D E = 0 := by
  classical
  obtain ⟨u,b,hb,hu,hmin⟩ := h.pivot hne
  obtain ⟨z,rfl⟩ := Multiset.exists_cons_of_mem hb
  refine ⟨u,?_⟩
  intro t ht
  let U := Set.image2 (shift u) P {D ∈ (↑t.powerset : Set Block) | Disjoint D s}
  have hU : U.Finite := hP.image2 _ ((finite_toSet t.powerset).subset fun _ hx => hx.1)
  let Q := {q ∈ U | ¬ Deg t 0 q}
  have hQ : Q.Finite := hU.subset (fun _ hx => hx.1)
  let k := fun q : MapB G => (b.1 - 1, q)
  let y := if b.1 = 0 then (0 : Multiset (Tag G)) else hQ.toFinset.val.map k
  have less : ∀ a ∈ y, a.1 < b.1 := by
    intro a ha
    unfold y at ha
    split at ha
    · simp at ha
    · obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp ha
      simp only [k]
      omega
  refine ⟨z.map (move u) + y, lighter z b u y less, Q, hQ, ?_, ?_⟩
  · intro q hq
    obtain ⟨p,hp,D,hD,rfl⟩ := hq.1
    have hd : D ⊆ t := mem_powerset.mp hD.1
    obtain ⟨a,ha,hc⟩ := h p hp
    have hle := hmin p hp a ha hc
    have hds := hD.2
    · rcases Multiset.mem_cons.mp ha with ha' | ha
      · subst a
        have hx := shift_pivot ht hd hds hu hc
        have hn : b.1 ≠ 0 := by
          intro e
          rw [e] at hx
          exact hq.2 hx
        refine ⟨k (shift u p D),Multiset.mem_add.mpr (.inr ?_),shift_zero hu.1,?_,?_⟩
        · simp only [y, hn, ite_false]
          exact Multiset.mem_map.mpr ⟨_, hQ.mem_toFinset.mpr hq,rfl⟩
        · simpa [k,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)] using hx
        · simp only [k,sub_self]
          exact Deg.const 0
      · exact ⟨move u a,Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨a,ha,rfl⟩)),
          shift_other ht hd hds hu hc hle⟩
  · intro p hp D hD hd
    by_cases he : Deg t 0 (shift u p D)
    · exact .inr fun E hE => (he E hE).trans (shift_zero hu.1)
    · exact .inl ⟨⟨p,hp,D,⟨mem_powerset.mpr hD,hd⟩,rfl⟩,he⟩

end Witness.PET
end

/-! ## Witness.Chain -/

/-! The invariant at a vertex of the auxiliary graph. -/
section
noncomputable section
namespace Witness.PET
open Finset
variable {L G C : Type} [AddCommGroup L] [AddCommGroup G]
  {g : Gauge L} {l : ℕ → L} {P : Set (MapB G)} {s t t' E : Block}
  {v : L} {w : ℕ → L} {δ ε : ℝ} {c d : G → C} {z : ℕ → C} {x y : G} {j : ℕ}

structure Chain (g : Gauge L) (l : ℕ → L) (P : Set (MapB G)) (s : Block) (v : L)
    (δ ε : ℝ) (w : ℕ → L) (j : ℕ) (c : G → C) (x : G) (t : Block) (z : ℕ → C) : Prop where
  last : z j = c x
  proper : ∀ i k, i < k → k ≤ j → z i = z k → ¬g.ok (w k - w i - v) (δ/2)
  past : ∀ i ≤ j, ∃ D ⊆ t, Disjoint D s ∧ g.ok (lab l D - (w j - w i)) (j*ε) ∧
    ∀ p ∈ P, c (x + p D) = z i

theorem Chain.start (h0 : ∀ p ∈ P, p ∅ = 0) :
    Chain g l P s v δ ε w 0 c x t (fun _ => c x) := by
  refine ⟨rfl, fun i k h h' => by omega, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨∅, empty_subset _, by simp, ?_, fun p hp => by simp [h0 p hp]⟩
  simpa [lab] using g.zero

theorem Chain.step (h : Chain g l P s v δ ε w j d x t z)
    (h0 : ∀ p ∈ P, p ∅ = 0) (hst : s ⊆ t) (htt : t ⊆ t')
    (he : E ⊆ t') (hb : RightBlock g l t (w (j+1) - w j) ε E)
    (hpos : 0 < ε) (hε : ↑(j+1 : ℕ) * ε ≤ δ/2)
    (hup : ∀ D ⊆ t, Disjoint D s → ∀ p ∈ P, c (y + p (D ∪ E)) = d (x + p D)) :
    Hit g l P s v δ c y t' ∨ ∃ z', Chain g l P s v δ ε w (j+1) c y t' z' := by
  classical
  have hprev (i : ℕ) (hi : i ≤ j) :
      ∃ F ⊆ t', F.Nonempty ∧ Disjoint F s ∧
        g.ok (lab l F - (w (j+1) - w i)) (↑(j+1 : ℕ)*ε) ∧
        ∀ p ∈ P, c (y + p F) = z i := by
    obtain ⟨D,hd,hd',ho,hc⟩ := h.past i hi
    have hdE := hb.2.1.symm.mono_left hd
    refine ⟨D ∪ E, union_subset (hd.trans htt) he, hb.1.mono subset_union_right,
      disjoint_union_left.mpr ⟨hd',hb.2.1.mono_right hst⟩, increment hdE ho hb.2.2,
      fun p hp => (hup D hd hd' p hp).trans (hc p hp)⟩
  by_cases bad : ∃ i ≤ j, z i = c y ∧ g.ok (w (j+1) - w i - v) (δ/2)
  · obtain ⟨i,hi,hc,ho⟩ := bad
    obtain ⟨F,hf,hn,hd,hg,hm⟩ := hprev i hi
    refine .inl ⟨F,hf,⟨hn,hd,?_⟩,fun p hp => (hm p hp).trans hc⟩
    have hg' := g.add hg ho
    rw [sub_add_sub_cancel] at hg'
    exact g.mono hg' (by linarith)
  · refine .inr ⟨fun i => if i ≤ j then z i else c y, by simp, ?_, ?_⟩
    · intro i k hik hk heq ho
      have hi : i ≤ j := by omega
      by_cases hkj : k ≤ j
      · exact h.proper i k hik hkj (by simpa [hi,hkj] using heq) ho
      · obtain rfl : k = j+1 := by omega
        exact bad ⟨i,hi,by simpa [hi] using heq,ho⟩
    · intro i hi
      by_cases hij : i ≤ j
      · obtain ⟨F,hf,_,hd,hg,hm⟩ := hprev i hij
        exact ⟨F,hf,hd,hg,by simpa [hij] using hm⟩
      · obtain rfl : i = j+1 := by omega
        refine ⟨∅, empty_subset _,by simp,?_,fun p hp => by simp [h0 p hp]⟩
        simp only [lab,sum_empty,sub_self]
        exact g.mono g.zero (by positivity)

end Witness.PET
end
end

/-! ## Witness.Refine -/

/-! Refining the palette remembers every old translated point, before
the old center and old blocks are chosen. -/
section
noncomputable section
namespace Witness.PET
open Finset
variable {L G : Type} [AddCommGroup L] [AddCommGroup G]
  {g : Gauge L} {l : ℕ → L} {P : Set (MapB G)} {s : Block} {u : MapB G}

def Reduced (g : Gauge L) (l : ℕ → L) (P : Set (MapB G)) (s : Block) (u : MapB G) : Prop :=
  ∀ t, s ⊆ t → ∃ Q : Set (MapB G), Finds g l Q t ∧
    ∀ p ∈ P, ∀ D ⊆ t, Disjoint D s →
      shift u p D ∈ Q ∨ ∀ E, Disjoint E t → shift u p D E = 0

theorem Reduced.refineColors (red : Reduced g l P s u) (hP : P.Finite)
    (t : Block) (hst : s ⊆ t) (X : Set G) (hX : X.Finite)
    (v : L) (ε : ℝ) (he : 0 < ε) (C : Type) [Finite C] [Nonempty C] :
    ∃ t', t ⊆ t' ∧ ∃ Y : Set G, Y.Finite ∧ ∀ c : G → C,
      ∃ z ∈ Y, ∃ E ⊆ t', RightBlock g l t v ε E ∧
        ∀ x ∈ X, ∀ D ⊆ t, Disjoint D s → ∀ p ∈ P,
          c (z + x - u E + p (D ∪ E)) = c (z + (x + p D)) := by
  classical
  obtain ⟨Q,hf,hq⟩ := red t hst
  let offs := Set.image2 (fun (p : MapB G) D => p D) P (↑t.powerset)
  have ofn : offs.Finite := hP.image2 _ (finite_toSet _)
  let A := Set.image2 (· + ·) X offs
  have afn : A.Finite := hX.image2 _ ofn
  let _ := afn.fintype
  obtain ⟨t',htt,Y,hy,hr⟩ := hf v ε he (A → C)
  refine ⟨t',htt,Y,hy,?_⟩
  intro c
  let col := fun z : G => fun a : A => c (z + a.val)
  obtain ⟨z,hz,E,hE,hb,hm⟩ := hr col
  refine ⟨z,hz,E,hE,hb,?_⟩
  intro x hx D hd hds p hp
  have hcol : col (z + shift u p D E) = col z := by
    rcases hq p hp D hd hds with h | h
    · exact hm _ h
    · rw [h E hb.2.1, add_zero]
  have ha : x + p D ∈ A :=
    ⟨x,hx,p D,⟨p,hp,D,mem_powerset.mpr hd,rfl⟩,rfl⟩
  rw [show z + x - u E + p (D ∪ E) = z + shift u p D E + (x + p D) by
    unfold shift; abel]
  exact congrFun hcol ⟨_,ha⟩

end Witness.PET
end
end

/-! ## Witness.Stage -/

/-! Successive finite stages of the label argument. -/
section
noncomputable section
namespace Witness.PET
open Finset
variable {L G : Type} [AddCommGroup L] [AddCommGroup G]
  {g : Gauge L} {l : ℕ → L} {P : Set (MapB G)} {s : Block} {u : MapB G}

theorem stages (red : Reduced g l P s u) (hP : P.Finite) (h0 : ∀ p ∈ P, p ∅ = 0)
    (v : L) (δ ε : ℝ) (he : 0 < ε) (C : Type) [Finite C] [Nonempty C]
    (w : ℕ → L) (j : ℕ) (hj : ↑j * ε ≤ δ/2) :
    ∃ t, s ⊆ t ∧ ∃ X : Set G, X.Finite ∧ ∀ c : G → C, ∃ x ∈ X,
      Hit g l P s v δ c x t ∨ ∃ z, Chain g l P s v δ ε w j c x t z := by
  classical
  induction j with
  | zero =>
    exact ⟨s,Subset.refl _,{0},Set.finite_singleton _,
      fun _ => ⟨0,rfl,.inr ⟨_,Chain.start h0⟩⟩⟩
  | succ j ih =>
    have hle : ↑j * ε ≤ δ/2 := by push_cast at hj; linarith
    obtain ⟨t,ht,X,hX,hx⟩ := ih hle
    obtain ⟨t',htt,Y,hY,hy⟩ := red.refineColors hP t ht X hX (w (j+1) - w j) ε he C
    let U := Set.image2 (· + ·) Y X
    have hu : U.Finite := hY.image2 _ hX
    let V := Set.image2 (· - ·) U (u '' (↑t'.powerset))
    have hv : V.Finite := hu.image2 _ ((finite_toSet _).image _)
    refine ⟨t',ht.trans htt,U ∪ V,hu.union hv,?_⟩
    intro c
    obtain ⟨z,hz,E,hE,hb,hup⟩ := hy c
    obtain ⟨x,hx',hit|⟨a,ha⟩⟩ := hx (fun a => c (z + a))
    · obtain ⟨D,hd,hd',hc⟩ := hit
      refine ⟨z+x,.inl ⟨z,hz,x,hx',rfl⟩,.inl ⟨D,hd.trans htt,hd',?_⟩⟩
      intro p hp
      rw [add_assoc]
      exact hc p hp
    · refine ⟨z+x-u E,.inr ⟨z+x,⟨z,hz,x,hx',rfl⟩,u E,
          ⟨E,mem_powerset.mpr hE,rfl⟩,rfl⟩,?_⟩
      exact ha.step h0 ht htt hE hb he hj (hup x hx')

theorem Reduced.close (h : Reduced g l P s u) (graphs : Graphs g)
    (hP : P.Finite) (h0 : ∀ p ∈ P, p ∅ = 0) : Finds g l P s := by
  intro v δ hd C _ _
  obtain ⟨m,w,hw⟩ := graphs v (δ/2) (by positivity) C
  let ε := (δ/2) / (m+1 : ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have hm : (m : ℝ) * ε ≤ δ/2 := by
    calc
      _ ≤ ((m : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) he.le
      _ = _ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨t,ht,X,hX,hx⟩ := stages h hP h0 v δ ε he C w m hm
  refine ⟨t,ht,X,hX,?_⟩
  intro c
  obtain ⟨x,h,hit|⟨z,hz⟩⟩ := hx c
  · exact ⟨x,h,hit⟩
  · obtain ⟨i,j,hij,hj,heq,ho⟩ := hw z
    exact False.elim (hz.proper i j hij hj heq ho)
end Witness.PET
end
end

/-! ## Witness.PET -/

/-! Polynomial exhaustion with a prescribed label, for any abelian group. -/
section
noncomputable section
namespace Witness
namespace PET
open Finset
variable {L G : Type} [AddCommGroup L] [AddCommGroup G]
  {g : Gauge L} {l : ℕ → L}

theorem finds_induction (graphs : Graphs g) (hl : Rich g l) (z : Multiset ℕ) :
    ∀ (w : Multiset (Tag G)), weight w = z → ∀ (s : Block) (P : Set (MapB G)),
      P.Finite → Covers s w P → Finds g l P s := by
  classical
  have wf : WellFounded (Multiset.IsDershowitzMannaLT (α := ℕ)) :=
    Multiset.wellFounded_isDershowitzMannaLT
  induction z using wf.induction with
  | h z ih =>
    intro w hw s P hP h
    rcases Set.eq_empty_or_nonempty P with rfl | hn
    · intro v δ hd C _ _
      obtain ⟨i,hi,ho⟩ := hl v δ hd s
      refine ⟨insert i s,subset_insert _ _,{0}, Set.finite_singleton _, fun c =>
        ⟨0,rfl,{i},by simp,⟨singleton_nonempty _, by simpa using hi, by simpa [lab] using ho⟩,?_⟩⟩
      simp [MonoAt]
    obtain ⟨u,hu⟩ := exhaust hP hn h
    have red : Reduced g l P s u := by
      intro t ht
      obtain ⟨v,hv,Q,hQ,hc,hs⟩ := hu t ht
      rw [hw] at hv
      exact ⟨Q,ih (weight v) hv v rfl t Q hQ hc,hs⟩
    apply red.close graphs hP
    intro p hp
    obtain ⟨_,_,hx⟩ := h p hp
    exact hx.1

theorem finds (graphs : Graphs g) (hl : Rich g l) (P : Set (MapB G))
    (s : Block) (hP : P.Finite) (h : ∀ p ∈ P, p ∅ = 0 ∧ ∃ d, Deg s d p) :
    Finds g l P s := by
  classical
  choose d hd using fun p : P => (h p.val p.property).2
  let _ := hP.fintype
  let f := fun p : P => (d p,p.val)
  let w := (univ : Finset P).val.map f
  apply finds_induction graphs hl (weight w) w rfl s P hP
  intro p hp
  let a : P := ⟨p,hp⟩
  refine ⟨f a,Multiset.mem_map.mpr ⟨a,mem_univ _,rfl⟩, (h p hp).1,
    (hd a).raise,?_⟩
  change Deg s (d a) (p - p)
  rw [sub_self]
  exact Deg.const 0
end PET

/-- The version used for infinite thinning. A finite set of possible
centers works for all colorings, by the stronger result PET.finds. -/
theorem polynomial_collision {L G C : Type} [AddCommGroup L] [AddCommGroup G]
    [Finite C] [Nonempty C] {g : Gauge L} {l : ℕ → L} (graphs : Graphs g)
    (hl : Rich g l) {P : Set (MapB G)} (hP : P.Finite)
    (s : Block) (h : ∀ p ∈ P, p ∅ = 0 ∧ ∃ d, Deg s d p)
    (v : L) {δ : ℝ} (hd : 0 < δ) (c : G → C) :
    ∃ E, RightBlock g l s v δ E ∧ ∃ x, PET.MonoAt P c x E := by
  obtain ⟨_,_,_,_,hX⟩ := PET.finds graphs hl P s hP h v δ hd C
  obtain ⟨x,_,E,_,he,hm⟩ := hX c
  exact ⟨E,he,x,hm⟩
end Witness
end
end

/-! ## Witness.PhasePalette -/

/-! A finite palette for phases modulo one in the ultrapower. -/
section
noncomputable section
namespace Witness
open Filter
theorem real_palette {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Set ℝ), s.Finite ∧ ∃ c : ℝ → s, ∀ x y, c (x+y) = c x → |y - rnd y| < ε := by
  obtain ⟨s,_,hs,cover⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).finite_cover_balls
    (half_pos he)
  have h (x : ℝ) : ∃ a : s, |Int.fract x - a.val| < ε/2 := by
    obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp (cover (a := Int.fract x)
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
    exact ⟨⟨a,ha⟩,by simpa [Metric.mem_ball,Real.dist_eq] using hx⟩
  choose c hc using h
  refine ⟨s,hs,c,?_⟩
  intro x y hxy
  have h₁ := hc (x+y)
  rw [hxy] at h₁
  have h₂ := hc x
  refine (round_nearest (⌊x+y⌋ - ⌊x⌋)).trans_lt ?_
  rw [Int.cast_sub]
  obtain ⟨h₃,h₄⟩ := abs_lt.mp h₁
  obtain ⟨h₅,h₆⟩ := abs_lt.mp h₂
  rw [abs_lt]
  constructor <;> linarith [Int.fract_add_floor x, Int.fract_add_floor (x+y)]

theorem far_palette {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Set ℝ), s.Finite ∧ ∃ c : Far ℝ → s, ∀ x y, c (x+y) = c x → CloseZ ε y := by
  obtain ⟨s,hs,c,h⟩ := real_palette he
  let _ := hs.fintype
  obtain ⟨d,hd⟩ := lift_palette c
  refine ⟨s,hs,d,?_⟩
  intro x y
  induction x,y using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_add]
    intro e
    refine Germ.liftPred_coe.mpr ?_
    filter_upwards [hd (f+g),hd f] with i h₁ h₂
    exact h (f i) (g i) (h₁.trans (e.trans h₂.symm))

theorem one_phase {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}
    (graphs : Graphs g) (hl : Rich g l) {P : Set (MapB (Far ℝ))} (hP : P.Finite)
    (s : Block) (h : ∀ p ∈ P, p ∅ = 0 ∧ ∃ d, Deg s d p)
    (v : L) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ E, RightBlock g l s v δ E ∧ ∀ p ∈ P, CloseZ ε (p E) := by
  obtain ⟨A,ha,c,hc⟩ := far_palette he
  let _ := ha.fintype
  have _ : Nonempty A := ⟨c 0⟩
  obtain ⟨E,hE,x,hx⟩ := polynomial_collision graphs hl hP s h v hd c
  exact ⟨E,hE,fun p hp => hc _ _ (hx p hp)⟩
end Witness
end
end

/-! ## Witness.PhaseStep -/

/-! A single new block controls all possible increments from the past. -/
section
noncomputable section
namespace Witness
open Finset
variable {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}

def Poly (p : MapB (Far ℝ)) : Prop := p ∅ = 0 ∧ ∃ d, Deg ∅ d p

def rise (p : MapB (Far ℝ)) (D : Block) : MapB (Far ℝ) :=
  fun E => p (D ∪ E) - p D

theorem phase_step (graphs : Graphs g) (hl : Rich g l) {P : Set (MapB (Far ℝ))}
    (hP : P.Finite) (h : ∀ p ∈ P, Poly p) (s : Block) (v : L)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ E, RightBlock g l s v δ E ∧ ∀ D ⊆ s, ∀ p ∈ P, CloseZ ε (p (D ∪ E) - p D) := by
  let Q := Set.image2 rise P (↑s.powerset)
  have hQ : Q.Finite := hP.image2 _ (finite_toSet _)
  have hp : ∀ q ∈ Q, q ∅ = 0 ∧ ∃ d, Deg s d q := by
    rintro _ ⟨p,hp,D,hd,rfl⟩
    obtain ⟨d,hh⟩ := (h p hp).2
    refine ⟨by simp [rise],d,?_⟩
    exact ((hh.translate (D := D) (by simp)).tail
      (union_subset (empty_subset _) (mem_powerset.mp hd))).sub (Deg.const (p D))
  obtain ⟨E,hE,hh⟩ := one_phase graphs hl hQ s hp v hd he
  exact ⟨E,hE,fun D hD p hp => hh (rise p D) ⟨p,hp,D,mem_powerset.mpr hD,rfl⟩⟩

def allowance (γ : ℝ) : ℕ → ℝ
  | 0 => γ/2
  | n+1 => (allowance γ n + γ)/2

theorem allowance_lt {γ : ℝ} (h : 0 < γ) (i : ℕ) : allowance γ i < γ := by
  induction i with
  | zero => rw [allowance]; linarith
  | succ i ih => rw [allowance]; linarith

theorem allowance_inc {γ : ℝ} (h : 0 < γ) (i : ℕ) : allowance γ i < allowance γ (i+1) := by
  rw [allowance]
  linarith [allowance_lt h i]

end Witness
end
end

/-! ## Witness.Thinning -/

/-! Preserve richness while making every finite union good for every phase. -/
section
noncomputable section
namespace Witness
open Finset
variable {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}

theorem phase_thin (graphs : Graphs g) (hl : Rich g l) {P : Set (MapB (Far ℝ))}
    (hP : P.Finite) (h : ∀ p ∈ P, Poly p) {γ : ℝ} (hg : 0 < γ) :
    ∃ b : Blocks, Rich g (regroup b l) ∧ ∀ p ∈ P, ∀ D, CloseZ γ (p (b D)) := by
  let req := fun (j : ℕ) (D E : Block) =>
    g.ok (lab l E - l j) (1 / (j + 1 : ℝ)) ∧
    ∀ F ⊆ D, ∀ p ∈ P, CloseZ (allowance γ (j+1) - allowance γ j) (p (F ∪ E) - p F)
  have step (j : ℕ) (D : Block) : ∃ E, E.Nonempty ∧ Disjoint E D ∧ req j D E := by
    obtain ⟨E,he,hh⟩ := phase_step graphs hl hP h D (l j)
      (show (0 : ℝ) < 1 / (j + 1 : ℝ) by positivity) (sub_pos.mpr (allowance_inc hg j))
    exact ⟨E,he.1,he.2.1,he.2.2,hh⟩
  obtain ⟨b,hb⟩ := block_stream step
  refine ⟨b,hl.perturb fun i => (hb i).1,?_⟩
  intro p hp D
  obtain ⟨j,hD⟩ := exists_nat_subset_range D
  suffices CloseZ (allowance γ j) (p (b D)) from this.mono (allowance_lt hg j).le
  induction j generalizing D with
  | zero =>
    have hd : D = ∅ := by simpa using hD
    rw [hd,b.empty,(h p hp).1,allowance]
    exact .zero (half_pos hg)
  | succ j ih =>
    have hprev : D.erase j ⊆ range j := by
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have hl := mem_range.mp (hD hi)
      exact mem_range.mpr (by omega)
    have h₁ := ih (D.erase j) hprev
    by_cases hj : j ∈ D
    · have h₂ := (hb j).2 _ (b.mono hprev) p hp
      have hc := h₂.add h₁
      rw [sub_add_cancel, sub_add_cancel, ← b.union, union_comm, singleton_union,
        insert_erase hj] at hc
      exact hc
    · rw [erase_eq_of_notMem hj] at h₁
      exact h₁.mono (allowance_inc hg j).le
end Witness
end
end

/-! ## Witness.BlockPolynomial -/

section
noncomputable section
namespace Witness
open Filter Finset
variable {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}

@[simp]
theorem regroup_id (l : ℕ → L) : regroup Blocks.id l = l := by
  funext i
  change lab l {i} = _
  simp [lab]

theorem regroup_comp (b c : Blocks) (l : ℕ → L) :
    regroup (b.comp c) l = regroup c (regroup b l) := by
  funext i
  exact (regroup_lab b l (c {i})).symm

theorem Rich.comp {b c : Blocks} (h : Rich g (regroup c (regroup b l))) :
    Rich g (regroup (b.comp c) l) := by rwa [regroup_comp]

namespace Poly
variable {p q : MapB (Far ℝ)}
theorem zero : Poly (fun _ => 0) := ⟨rfl,0,Deg.const _⟩
theorem restrict (hp : Poly p) (b : Blocks) : Poly (fun E => p (b E)) := by
  obtain ⟨hz,d,hd⟩ := hp
  exact ⟨by simp [b.empty,hz],d,hd.restrict b⟩
theorem add (hp : Poly p) (hq : Poly q) : Poly (fun E => p E + q E) := by
  obtain ⟨hz,d,hd⟩ := hp
  obtain ⟨hz',e,he⟩ := hq
  exact ⟨by simp [hz,hz'],max d e,(hd.mono (le_max_left _ _)).add (he.mono (le_max_right _ _))⟩
theorem mul (hp : Poly p) (hq : Poly q) : Poly (fun E => p E * q E) := by
  obtain ⟨hz,d,hd⟩ := hp
  obtain ⟨hz',e,he⟩ := hq
  exact ⟨by simp [hz],d+e,hd.mul he⟩
theorem scale (hp : Poly p) (a : Far ℝ) : Poly (fun E => a * p E) := by
  obtain ⟨hz,d,hd⟩ := hp
  exact ⟨by simp [hz],0+d,(Deg.const a).mul hd⟩
end Poly
end Witness
end
end

/-! ## Witness.Round -/

/-! An integer-valued difference smaller than one in absolute value vanishes. -/
section
noncomputable section
namespace Witness
open Filter Finset

def Whole (x : Far ℝ) : Prop := Germ.LiftPred (fun a : ℝ => ∃ m : ℤ, a = m) x
def Small (ε : ℝ) (x : Far ℝ) : Prop := Germ.LiftPred (fun a : ℝ => |a| < ε) x

theorem Whole.sub {x y : Far ℝ} (hx : Whole x) (hy : Whole y) : Whole (x - y) := by
  induction x,y using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_sub]
    refine Germ.liftPred_coe.mpr ?_
    filter_upwards [Germ.liftPred_coe.mp hx,Germ.liftPred_coe.mp hy] with i hi hj
    obtain ⟨m,hm⟩ := hi
    obtain ⟨n,hn⟩ := hj
    exact ⟨m - n, by rw [Pi.sub_apply,hm,hn,Int.cast_sub]⟩

theorem Small.sub {x y : Far ℝ} {ε : ℝ} (hx : Small ε x) (hy : Small ε y) :
    Small (2 * ε) (x-y) := by
  induction x,y using Germ.inductionOn₂ with
  | h f g =>
    rw [← Germ.coe_sub]
    refine Germ.liftPred_coe.mpr ?_
    filter_upwards [Germ.liftPred_coe.mp hx,Germ.liftPred_coe.mp hy] with i hi hj
    rw [two_mul]
    exact (abs_sub _ _).trans_lt (add_lt_add hi hj)

theorem Whole.vanish {x : Far ℝ} {ε : ℝ} (hx : Whole x) (hs : Small ε x) (h : ε ≤ 1) :
    x = 0 := by
  induction x using Germ.inductionOn with
  | h f =>
    rw [← Germ.coe_zero,Germ.coe_eq]
    filter_upwards [Germ.liftPred_coe.mp hx,Germ.liftPred_coe.mp hs] with i hi hj
    obtain ⟨m,hm⟩ := hi
    have hh : |f i| < 1 := lt_of_lt_of_le hj h
    rw [hm,abs_lt] at hh
    have mk : -1 < m ∧ m < 1 := by exact_mod_cast hh
    rw [hm,show m = 0 by omega,Int.cast_zero]
    rfl

theorem Deg.transfer {p q : MapB (Far ℝ)} {s : Block} {d : ℕ} {ε : ℝ}
    (hp : Deg s d p) (hq : ∀ E, Disjoint E s → Whole (q E))
    (herr : ∀ E, Disjoint E s → Small ε (p E - q E))
    (h : 2^(d+1) * ε ≤ 1) : Deg s d q := by
  induction d generalizing p q ε s with
  | zero =>
    intro E hd
    have he := (herr E hd).sub (herr ∅ (by simp))
    rw [hp E hd,show p ∅ - q E - (p ∅ - q ∅) = q ∅ - q E by abel] at he
    exact (sub_eq_zero.mp (((hq ∅ (by simp)).sub (hq E hd)).vanish he (by simpa using h))).symm
  | succ d ih =>
    intro D hd
    refine ih (ε := 2*ε) (hp D hd) ?_ ?_ ?_
    · intro E hE
      have he := (disjoint_union_right.mp hE).1
      exact (hq _ (disjoint_union_left.mpr ⟨hd,he⟩)).sub (hq E he)
    · intro E hE
      have he := (disjoint_union_right.mp hE).1
      have a := (herr _ (disjoint_union_left.mpr ⟨hd,he⟩)).sub (herr E he)
      convert a using 1
      simp only [jump]
      abel
    · rw [pow_succ _ (d+1),mul_assoc] at h
      exact h

def farRound : Far ℝ → Far ℝ := Germ.map (fun a : ℝ => (rnd a : ℝ))

theorem farRound_zero : farRound 0 = 0 := by
  have h : rnd 0 = 0 := by simpa using rnd_int 0
  change (Germ.ofFun (fun _ : ℕ => (rnd 0 : ℝ)) : Far ℝ) =
    Germ.ofFun (fun _ : ℕ => (0 : ℝ))
  simp [h]

theorem farRound_whole (x : Far ℝ) : Whole (farRound x) := by
  refine Germ.inductionOn x ?_
  intro f
  exact Germ.liftPred_coe.mpr (Eventually.of_forall fun i => ⟨rnd (f i), rfl⟩)

theorem CloseZ.small {x : Far ℝ} {ε : ℝ} (hx : CloseZ ε x) :
    Small ε (x - farRound x) := by
  induction x using Germ.inductionOn with
  | h f => exact hx

theorem Deg.round {p : MapB (Far ℝ)} {d : ℕ}
    (hp : Deg ∅ d p) (h : ∀ E, CloseZ (1/2^(d+1)) (p E)) :
    Deg ∅ d (fun E => farRound (p E)) := by
  refine hp.transfer (ε := 1/2^(d+1)) (fun E _ => farRound_whole _)
    (fun E _ => (h E).small) ?_
  rw [mul_one_div,div_self (by positivity)]

end Witness
end
end

/-! ## Witness.Expression -/

/-! Successive thinning for centered expressions. -/
section
noncomputable section
namespace Witness
open Filter Finset

abbrev Inputs := MapB (Far ℤ)
abbrev Vector := ℕ → Phase
def eval (f : Vector) (x : Inputs) (D : Block) : Far ℝ :=
  Germ.map₂ (fun (j : ℕ) (t : ℤ) => f j t) (Germ.ofFun id) (x D)
def ints : Vector := fun _ t => t

inductive LiftCentered : Vector → Prop
  | zero : LiftCentered (fun _ _ => 0)
  | var : LiftCentered ints
  | add {p q} : LiftCentered p → LiftCentered q → LiftCentered (fun i t => p i t + q i t)
  | mul {p q} : LiftCentered p → LiftCentered q → LiftCentered (fun i t => p i t * q i t)
  | scale (a : ℕ → ℝ) {p} : LiftCentered p → LiftCentered (fun i t => a i * p i t)
  | round {p} : LiftCentered p → LiftCentered (fun i t => rnd (p i t))
def onBlocks (x : Inputs) (b : Blocks) : Inputs := fun E => x (b E)
def Regular (x : Inputs) := Poly (eval ints x)
theorem Regular.cut {x : Inputs} (h : Regular x) (b : Blocks) : Regular (onBlocks x b) :=
  Poly.restrict h b

variable {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}
def Tame (g : Gauge L) (f : Vector) : Prop :=
  ∀ (l : ℕ → L), Rich g l → ∀ x : Inputs, Regular x →
    ∃ b : Blocks, Rich g (regroup b l) ∧ Poly (eval f (onBlocks x b))

theorem Tame.two {p q : Vector} (h : Tame g p) (k : Tame g q) (hl : Rich g l)
    {x : Inputs} (hx : Regular x) :
    ∃ b : Blocks, Rich g (regroup b l) ∧ Poly (eval p (onBlocks x b)) ∧
      Poly (eval q (onBlocks x b)) := by
  obtain ⟨b,hb,hp⟩ := h l hl x hx
  obtain ⟨c,hc,hq⟩ := k _ hb _ (hx.cut b)
  exact ⟨b.comp c,hc.comp,hp.restrict c,hq⟩

theorem LiftCentered.tame {f : Vector} (hf : LiftCentered f) (graphs : Graphs g) : Tame g f := by
  induction hf with
  | zero =>
    intro l h x _
    refine ⟨Blocks.id,by simpa,?_⟩
    have e : eval (fun _ _ => 0) (onBlocks x Blocks.id) = fun _ => 0 := by
      funext E
      unfold eval
      induction (onBlocks x Blocks.id E) using Germ.inductionOn with
      | h f => rfl
    rw [e]
    exact Poly.zero
  | var =>
    intro l h x hx
    exact ⟨Blocks.id,by simpa,hx⟩
  | @add p q _ _ ih jh =>
    intro l h x hx
    obtain ⟨b,hb,hp,hq⟩ := ih.two jh h hx
    refine ⟨b,hb,?_⟩
    convert hp.add hq using 1
    funext E
    unfold eval
    induction (onBlocks x b E) using Germ.inductionOn with
    | h f => rfl
  | @mul p q _ _ ih jh =>
    intro l h x hx
    obtain ⟨b,hb,hp,hq⟩ := ih.two jh h hx
    refine ⟨b,hb,?_⟩
    convert hp.mul hq using 1
    funext E
    unfold eval
    induction (onBlocks x b E) using Germ.inductionOn with
    | h f => rfl
  | scale a _ ih =>
    intro l h x hx
    obtain ⟨b,hb,hp⟩ := ih l h x hx
    refine ⟨b,hb,?_⟩
    convert hp.scale (Germ.ofFun a) using 1
    funext E
    unfold eval
    induction (onBlocks x b E) using Germ.inductionOn with
    | h f => rfl
  | @round p _ ih =>
    intro l h x hx
    obtain ⟨b,hb,hp⟩ := ih l h x hx
    obtain ⟨d,hd⟩ := hp.2
    let q := eval p (onBlocks x b)
    obtain ⟨c,hc,hq⟩ := phase_thin graphs hb (Set.finite_singleton q)
      (by simpa using hp) (show (0 : ℝ) < 1/2^(d+1) by positivity)
    refine ⟨b.comp c,hc.comp,?_⟩
    have hr : Poly (fun E => farRound (q (c E))) :=
      ⟨by simp [c.empty,show q ∅ = 0 from hp.1,farRound_zero],d,
        (hd.restrict c).round (hq q rfl)⟩
    convert hr using 1
    funext E
    unfold q eval onBlocks
    change Germ.map₂ (fun (j : ℕ) (t : ℤ) => (rnd (p j t) : ℝ)) (Germ.ofFun id)
      (x (b (c E))) = farRound (Germ.map₂ (fun (j : ℕ) (t : ℤ) => p j t) (Germ.ofFun id)
      (x (b (c E))))
    induction (x (b (c E))) using Germ.inductionOn with
    | h f => rfl
end Witness
end
end

/-! ## Witness.Affine -/

/-! Products and real linear combinations of the branches of a generalized polynomial. -/
section
noncomputable section
namespace Witness
open Finset

def Affine (p : Phase) : Prop := ∃ b : ℝ, ∃ f, Centered f ∧ p = fun n => b + f n

structure LinearClass (C : Phase → Prop) : Prop where
  zero : C (fun _ => 0)
  add : ∀ {p q}, C p → C q → C (fun n => p n + q n)
  scale : ∀ (a : ℝ) {p}, C p → C (fun n => a * p n)

theorem centered_linear : LinearClass Centered := ⟨.zero, .add, .scale⟩

theorem Centered.affine {p} (hp : Centered p) : Affine p :=
  ⟨0,p,hp, by simp⟩

theorem affine_const (c : ℝ) : Affine (fun _ => c) :=
  ⟨c, _, .zero, by simp⟩

theorem affine_linear : LinearClass Affine where
  zero := affine_const _
  add := by
    rintro _ _ ⟨b,p,hp,rfl⟩ ⟨c,q,hq,rfl⟩
    exact ⟨b+c, _, hp.add hq, by funext; ring⟩
  scale := by
    rintro a _ ⟨b,p,hp,rfl⟩
    exact ⟨a*b, _, hp.scale a, by funext; ring⟩

theorem centered_right_mul {p q} (hp : Centered p) (hq : Affine q) :
    Centered (fun n => p n * q n) := by
  obtain ⟨b,q,hq,rfl⟩ := hq
  convert (hp.scale b).add (hp.mul hq) using 1
  funext; ring

theorem affine_mul {p q} (hp : Affine p) (hq : Affine q) :
    Affine (fun n => p n * q n) := by
  obtain ⟨a,p,hp,rfl⟩ := hp
  convert affine_linear.add (affine_linear.scale a hq) (centered_right_mul hp hq).affine using 1
  funext; ring

namespace LinearClass
variable {C : Phase → Prop} (L : LinearClass C) {p q : Phase}
include L
theorem fits_add (hp : Fits C p) (hq : Fits C q) : Fits C (fun n => p n + q n) :=
  hp.pair hq (· + ·) (fun _ _ => L.add)

theorem fits_scale (a : ℝ) (hp : Fits C p) : Fits C (fun n => a * p n) :=
  hp.bind (a * ·) fun _ h => Fits.one (L.scale a h)

theorem fits_neg (hp : Fits C p) : Fits C (fun n => -p n) := by
  simpa using L.fits_scale (-1) hp

theorem fits_lin {k : ℕ} (a : Fin k → ℝ) (f : Fin k → Time)
    (h : ∀ i, Fits C (fun n => f i n)) : Fits C (lin a f) := by
  unfold lin
  generalize (univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simpa using Fits.one L.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact L.fits_add (L.fits_scale (a i) (h i)) ih

end LinearClass
end Witness
end
end

/-! ## Witness.Candidates -/

/-! Finite alternatives, including the unrestricted ideal factor. -/
section
noncomputable section
namespace Witness

theorem affine_floor {p : Phase} (hp : Affine p) : Fits Affine (fun n => ⌊p n⌋) := by
  obtain ⟨b,p,hp,rfl⟩ := hp
  let choice := fun (k : ℤ) (n : ℤ) => (k : ℝ) + (rnd (p n) : ℝ)
  let s := Set.Icc ⌊b-1⌋ ⌊b+1⌋
  refine ⟨choice '' s, (Set.finite_Icc _ _).image _, ?_, Near.always ?_⟩
  · rintro _ ⟨k, _, rfl⟩
    exact ⟨_,_, hp.round,rfl⟩
  · intro n
    let k := ⌊b + p n - (rnd (p n) : ℝ)⌋
    obtain ⟨h₁,h₂⟩ := rnd_bound (p n)
    have hk : k ∈ s := ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩
    refine ⟨choice k, ⟨k, hk, rfl⟩, ?_⟩
    simp [choice, k, Int.floor_sub_intCast]

theorem centered_floor {p : Phase} (hp : Centered p) {θ : ℝ} (h : 0 < θ) (h' : θ < 1) :
    Fits Centered (fun n => ⌊θ + p n⌋) := by
  refine ⟨{fun n => (rnd (p n) : ℝ)}, Set.finite_singleton _, ?_, ?_⟩
  · simpa using hp.round
  refine (Near.test hp (lt_min h (sub_pos.mpr h'))).mono ?_
  intro n hn
  obtain ⟨hl,hu⟩ := abs_lt.mp hn
  have h₁ := min_le_left θ (1-θ)
  have h₂ := min_le_right θ (1-θ)
  refine ⟨_,rfl,?_⟩
  exact congrArg Int.cast ((Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩ :
    ⌊θ + p n⌋ = rnd (p n)).symm)

theorem GP.fits {p : Time} (h : GP p) : Fits Affine (fun n => p n) := by
  induction h with
  | const z => exact .one (affine_const _)
  | var => exact .one Centered.var.affine
  | add _ _ hi hj => simpa using affine_linear.fits_add hi hj
  | neg _ hi => simpa using affine_linear.fits_neg hi
  | mul _ _ hi hj =>
    simpa using hi.pair hj (· * ·) (fun _ _ => affine_mul)
  | floor a p _ ih =>
    exact (affine_linear.fits_lin a p ih).bind (fun x => (⌊x⌋ : ℝ)) fun _ => affine_floor

theorem Admissible.fits {p : Time} (h : Admissible p) : Fits Centered (fun n => p n) := by
  induction h with
  | zero => simpa using Fits.one Centered.zero
  | var => exact .one Centered.var
  | add _ _ hi hj => simpa using centered_linear.fits_add hi hj
  | neg _ hi => simpa using centered_linear.fits_neg hi
  | ideal _ hj hi =>
    simpa using hi.pair hj.fits (· * ·) (fun _ _ => centered_right_mul)
  | floor θ h h' a p _ ih =>
    exact (centered_linear.fits_lin a p ih).bind (fun x => (⌊θ+x⌋ : ℝ))
      fun _ h₀ => centered_floor h₀ h h'

/-- We may pool all the lists, since we will seek simultaneous returns. -/
theorem finite_candidates {k : ℕ} (q : Fin k → Time) (hq : ∀ i, Admissible (q i)) :
    ∃ L : Set Time, L.Finite ∧ (∀ p ∈ L, IntegralCentered p) ∧
      Near (fun n => ∀ i, ∃ p ∈ L, p n = q i n) := by
  have h := fun i => (hq i).fits
  unfold Fits at h
  choose s hs ht hu using h
  let R := fun (p : Phase) (n : ℤ) => rnd (p n)
  refine ⟨R '' (⋃ i, s i), (Set.finite_iUnion hs).image _, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact (ht i p hi).round
  · have a := Near.all (Set.finite_univ (α := Fin k))
      (P := fun i n => ∃ p ∈ s i, p n = (q i n : ℝ)) (fun i _ => hu i)
    refine a.mono ?_
    intro n hn i
    obtain ⟨p,hp,hpn⟩ := hn i trivial
    exact ⟨R p, ⟨p, Set.mem_iUnion.mpr ⟨i,hp⟩, rfl⟩, (congrArg rnd hpn).trans (rnd_int _)⟩

end Witness
end
end

/-! ## Witness.Uniform -/

/-! Simultaneous thinning and one terminal application of polynomial exhaustion. -/
section
noncomputable section
namespace Witness
open Filter Finset
variable {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}

theorem tame_many (graphs : Graphs g) {P : Set Vector}
    (hP : P.Finite) (h : ∀ f ∈ P, LiftCentered f) (hl : Rich g l) {x : Inputs} (hx : Regular x) :
    ∃ b : Blocks, Rich g (regroup b l) ∧ ∀ f ∈ P, Poly (eval f (onBlocks x b)) := by
  induction P,hP using Set.Finite.induction_on generalizing l x with
  | empty => exact ⟨Blocks.id,by simpa,by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨b,hb,ha⟩ := (h a (.inl rfl)).tame graphs _ hl _ hx
    obtain ⟨c,hc,hs⟩ := ih (fun f hf => h f (.inr hf)) hb (hx.cut b)
    refine ⟨b.comp c,hc.comp,?_⟩
    rintro f (e|hf)
    · change f = a at e
      rw [e]
      exact ha.restrict c
    · exact hs _ hf

theorem uniform {C : Type} [Finite C] [Nonempty C] (graphs : Graphs g) (hl : Rich g l)
    {x : Inputs} (hx : Regular x) {P : Set Vector} (hP : P.Finite)
    (h : ∀ f ∈ P, LiftCentered f) (v : L) {δ γ : ℝ} (hd : 0 < δ) (hg : 0 < γ)
    (col : Far ℝ → C) : ∃ E, RightBlock g l ∅ v δ E ∧ ∃ y,
      ∀ f ∈ P, CloseZ γ (eval f x E) ∧ col (y + eval f x E) = col y := by
  obtain ⟨b,hb,hbP⟩ := tame_many graphs hP h hl hx
  let Q := fun f => eval f (onBlocks x b)
  obtain ⟨c,hc,hcP⟩ := phase_thin graphs hb (hP.image Q)
    (by rintro _ ⟨f,hf,rfl⟩; exact hbP _ hf) hg
  let d := b.comp c
  let R := fun f => eval f (onBlocks x d)
  have hh : ∀ p ∈ R '' P, Poly p := by
    rintro _ ⟨f,hf,rfl⟩
    exact (hbP f hf).restrict c
  obtain ⟨E,he,y,hy⟩ := polynomial_collision graphs (show Rich g (regroup d l) from hc.comp)
    (hP.image R) ∅ hh v hd col
  refine ⟨d E,⟨d.pos he.1,by simp,?_⟩,y,fun f hf =>
    ⟨hcP (Q f) ⟨_,hf,rfl⟩ E, hy (R f) ⟨_,hf,rfl⟩⟩⟩
  rw [← regroup_lab]
  exact he.2.2
end Witness
end
end

/-! ## Witness.Shape -/

/-! A countable grammar with no bounds on the numerical parameters. -/
section
noncomputable section
namespace Witness

inductive Shape
  | zero | var
  | add (u v : Shape)
  | mul (u v : Shape)
  | scale (u : Shape)
  | round (u : Shape)
  deriving Countable

def Shape.names : Shape → Phase → Prop
  | .zero, f => f = fun _ => 0
  | .var, f => f = fun t : ℤ => (t : ℝ)
  | .add u v, f => ∃ p q, u.names p ∧ v.names q ∧ f = fun t => p t + q t
  | .mul u v, f => ∃ p q, u.names p ∧ v.names q ∧ f = fun t => p t * q t
  | .scale u, f => ∃ a : ℝ, ∃ p, u.names p ∧ f = fun t => a * p t
  | .round u, f => ∃ p, u.names p ∧ f = fun t => (rnd (p t) : ℝ)

theorem Centered.named {f : Phase} (hf : Centered f) : ∃ a : Shape, a.names f := by
  induction hf with
  | zero => exact ⟨.zero,rfl⟩
  | var => exact ⟨.var,rfl⟩
  | add _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    exact ⟨.add u v,_,_,hu,hv,rfl⟩
  | mul _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    exact ⟨.mul u v,_,_,hu,hv,rfl⟩
  | scale a _ ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨.scale u,a,_,hu,rfl⟩
  | round _ ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨.round u,_,hu,rfl⟩

theorem Shape.lift {a : Shape} {f : Vector} (hf : ∀ j, a.names (f j)) :
    LiftCentered f := by
  induction a generalizing f with
  | zero =>
    simp only [Shape.names] at hf
    rw [funext hf]
    exact .zero
  | var =>
    simp only [Shape.names] at hf
    rw [funext hf]
    exact .var
  | add u v ih jh =>
    simp only [Shape.names] at hf
    choose p q hp hq he using hf
    rw [funext he]
    exact .add (ih hp) (jh hq)
  | mul u v ih jh =>
    simp only [Shape.names] at hf
    choose p q hp hq he using hf
    rw [funext he]
    exact .mul (ih hp) (jh hq)
  | scale u ih =>
    simp only [Shape.names] at hf
    choose a p hp he using hf
    rw [funext he]
    exact .scale a (ih hp)
  | round u ih =>
    simp only [Shape.names] at hf
    choose p hp he using hf
    rw [funext he]
    exact .round (ih hp)
end Witness
end
end

/-! ## Witness.Finite -/

/-! Return from a coloring of germs to a single (standard) finite stage. -/
section
noncomputable section
namespace Witness
open Filter Finset

def total (a : ℕ → ℤ) (E : Block) : ℤ := ∑ i ∈ E, a i
def samples (a : ℕ → ℕ → ℤ) : Inputs := fun E => Germ.ofFun fun j => total (a j) E

theorem samples_regular (a : ℕ → ℕ → ℤ) : Regular (samples a) := by
  have e : eval ints (samples a) =
      fun E : Block => ∑ i ∈ E, (Germ.ofFun (fun j => (a j i : ℝ)) : Far ℝ) := by
    funext E
    change (Germ.ofFun (fun j => (total (a j) E : ℝ)) : Far ℝ) = _
    have h : (fun j => (total (a j) E : ℝ)) = ∑ i ∈ E, (fun j => (a j i : ℝ)) := by
      funext j
      simp [total,Finset.sum_apply]
    rw [h]
    exact map_sum (Germ.coeAddHom horizon) _ _
  unfold Regular
  rw [e]
  exact ⟨by simp, 1, Deg.sum _⟩

def Handles {C : Type} (γ : ℝ) (c : ℤ → C) (y t : ℤ) (f : Phase) : Prop :=
  |f t - rnd (f t)| < γ ∧ ∀ m : ℤ, f t = m → c (y+m) = c y

theorem varying_palette {C : Type} [Finite C] (c : ℕ → ℤ → C) :
    ∃ col : Far ℝ → C, ∀ f : ℕ → ℝ, ∀ᶠ j in horizon, c j ⌊f j⌋ = col f := by
  obtain ⟨d,hd⟩ := lift_palette (fun a : ℕ × ℝ => c a.1 ⌊a.2⌋)
  exact ⟨fun x => d (Germ.map₂ Prod.mk (Germ.ofFun id) x),
    fun f => hd (fun j => (j,f j))⟩

theorem handles_eventually {C : Type} {c : ℕ → ℤ → C} {col : Far ℝ → C}
    (hc : ∀ f : ℕ → ℝ, ∀ᶠ j in horizon, c j ⌊f j⌋ = col f)
    {γ : ℝ} (y : ℕ → ℝ) (t : ℕ → ℤ) (f : Vector)
    (he : CloseZ γ (Germ.ofFun (fun j => f j (t j))))
    (hm : col ((Germ.ofFun y : Far ℝ) + (Germ.ofFun (fun j => f j (t j)) : Far ℝ)) = col y) :
    ∀ᶠ j in horizon, Handles γ (c j) ⌊y j⌋ (t j) (f j) := by
  filter_upwards [Germ.liftPred_coe.mp he,hc y,hc (fun j => y j + f j (t j))] with j hj hy hz
  refine ⟨hj,?_⟩
  intro m h
  have hx := hz.trans (hm.trans hy.symm)
  rwa [h,Int.floor_add_intCast] at hx
end Witness
end
end

/-! ## Witness.Bound -/

/-! A uniform, finite initial segment suffices for each shape bound.
The index n of the initial segment is chosen before the coefficients,
the coloring, and the integer inputs. -/
section
noncomputable section
namespace Witness
open Filter Finset

variable {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}

def Solves (g : Gauge L) (l : ℕ → L) (v : L) (δ γ : ℝ) {k : ℕ} (u : Fin k → Shape)
    (r N : ℕ) : Prop :=
  ∀ (a : ℕ → ℤ) (f : Fin k → Phase), (∀ i, (u i).names (f i)) →
    ∀ c : ℤ → Fin r, ∃ E ⊆ range N, RightBlock g l ∅ v δ E ∧
      ∃ y, ∀ i, Handles γ c y (total a E) (f i)

theorem finite_bound (graphs : Graphs g) (hl : Rich g l) (v : L)
    {δ γ : ℝ} (hd : 0 < δ) (hg : 0 < γ) {k : ℕ} (u : Fin k → Shape) (r : ℕ) :
    ∃ N, Solves g l v δ γ u r N := by
  classical
  by_contra contra
  unfold Solves at contra
  push Not at contra
  choose a f hf c bad using contra
  have _ : Nonempty (Fin r) := ⟨c 0 0⟩
  let F := fun (i : Fin k) (j : ℕ) => f j i
  have hF : ∀ p ∈ Set.range F, LiftCentered p := by
    rintro _ ⟨i,rfl⟩
    exact Shape.lift (a := u i) fun j => hf j i
  obtain ⟨col,hc⟩ := varying_palette c
  obtain ⟨E,hE,y,hy⟩ := uniform graphs hl (samples_regular a)
    (Set.finite_range F) hF v hd hg col
  obtain ⟨m,hm⟩ := exists_nat_subset_range E
  have htail : ∀ᶠ j in horizon, E ⊆ range j :=
    ((eventually_ge_atTop m).filter_mono horizon_le).mono fun _ e => hm.trans (range_mono e)
  induction y using Germ.inductionOn with
  | h y =>
    have ok : ∀ᶠ j in horizon, ∀ i, Handles γ (c j) ⌊y j⌋ (total (a j) E) (f j i) := by
      refine eventually_all.mpr ?_
      intro i
      have H := hy (F i) ⟨i,rfl⟩
      exact handles_eventually hc y (fun j => total (a j) E) (F i) H.1 H.2
    obtain ⟨j,hj,hj'⟩ := (htail.and ok).exists
    obtain ⟨i,hi⟩ := bad j E hj hE ⌊y j⌋
    exact hi (hj' i)

end Witness
end
end

/-! ## Witness.Requests -/

/-! Countable scheduling. A request records finitely many shapes,
the palette size, and a positive reciprocal tolerance. -/
section
noncomputable section
namespace Witness
open Finset Filter

abbrev Request := Σ k : ℕ, (Fin k → Shape) × ℕ × ℕ

def Gives (D : Set ℕ) (R : Request) : Prop :=
  ∀ (P : ℕ) (f : Fin R.1 → Phase), (∀ i, (R.2.1 i).names (f i)) →
    ∀ c : ℤ → Fin R.2.2.1, ∃ h ∈ D, 0 < h ∧ ∃ y : ℤ,
      ∀ i, Handles (1/(R.2.2.2+1 : ℝ)) c y (P*h : ℕ) (f i)

theorem schedule {α : Type} [Countable α] [Nonempty α] :
    ∃ e : ℕ → α, ∀ x B, ∃ j > B, e j = x := by
  obtain ⟨f,hf⟩ := exists_surjective_nat α
  refine ⟨fun j => f j.unpair.1,?_⟩
  intro x B
  obtain ⟨n,rfl⟩ := hf x
  exact ⟨Nat.pair n (B+1),lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.right_le_pair _ _),
    by simp⟩

theorem one_request {k : ℕ} (q : Fin k → Time) (hq : ∀ i, Admissible (q i)) (r : ℕ) :
    ∃ R : Request, ∀ D, Gives D R → ∀ (P : ℕ) (c : ℤ → Fin r),
      ∃ h ∈ D, 0 < h ∧ ∃ y : ℤ, ∀ i, c (y + q i (P*h : ℕ)) = c y := by
  classical
  obtain ⟨A,hA,hcent,H,hH,ht,δ,hd,good⟩ := finite_candidates q hq
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hd
  let cast := fun (p : Time) (z : ℤ) => (p z : ℝ)
  let U := H ∪ cast '' A
  have hU : U.Finite := hH.union (hA.image _)
  have hf : ∀ f ∈ U, Centered f := by
    rintro f (h|⟨p,hp,rfl⟩)
    · exact ht f h
    · exact hcent p hp
  let _ := hU.fintype
  let e := Fintype.equivFin U
  let f := fun i => (e.symm i).val
  choose u hu using fun i => (hf (f i) (e.symm i).property).named
  refine ⟨⟨_,u,r,m⟩,?_⟩
  intro D hD P c
  obtain ⟨h,hh,hp,y,hc⟩ := hD P f hu c
  have all (F : Phase) (hF : F ∈ U) : Handles (1/(m+1 : ℝ)) c y (P*h : ℕ) F := by
    have hv := hc (e ⟨F,hF⟩)
    change Handles (1/(m+1 : ℝ)) c y (P*h : ℕ) (e.symm (e ⟨F,hF⟩)).val at hv
    rw [e.symm_apply_apply] at hv
    exact hv
  refine ⟨h,hh,hp,y,?_⟩
  intro i
  obtain ⟨p,hp,he⟩ := good (P*h : ℕ) (fun F hF => ((all F (.inl hF)).1.trans hm)) i
  exact (all (cast p) (.inr ⟨_,hp,rfl⟩)).2 _ (congrArg Int.cast he)

end Witness
end
end

/-! ## Witness.Assembly -/

/-! One infinite set, with the dilation at each stage chosen independently. -/
section
noncomputable section
namespace Witness
open Filter Finset

structure Tile where
  len : ℕ
  bound : 2 ≤ len
  moves : Set ℕ
  small : ∀ h ∈ moves, 0 < h ∧ h < len
  bit : ℕ → ZMod 2
  good : Finset ℕ
  inside : good ⊆ range len
  flip : ∀ i ∈ good, ∀ h ∈ moves, i+h < len ∧ bit (i+h) = bit i + 1

def Accurate (T : Tile) (ε : ℝ) : Prop :=
  (1-ε) * T.len < (T.good.card : ℝ)

def HasTiles : Prop :=
  ∀ R : Request, ∀ ε : ℝ, 0 < ε → ∃ T : Tile, Accurate T ε ∧ Gives T.moves R

def along (T : ℕ → Tile) (P : ℕ → ℕ) : Set ℕ :=
  {n | ∃ j h, h ∈ (T j).moves ∧ n = P j * h}

structure Recurring (S : Set ℕ) : Prop where
  times : UnboundedTimes S
  colors : ColorReturns S
  opens : OpenReturns S

theorem assemble (tiles : HasTiles) (ε : ℕ → ℝ) (he : ∀ j, 0 < ε j) :
    ∃ T : ℕ → Tile, (∀ j, Accurate (T j) (ε j)) ∧
      ∀ P : ℕ → ℕ, (∀ j, 0 < P j) → Tendsto P atTop atTop → Recurring (along T P) := by
  let _ : Nonempty Request := ⟨⟨0,fun _ => .zero,0,0⟩⟩
  obtain ⟨e,hs⟩ := schedule (α := Request)
  choose T ht hT using fun j => tiles (e j) (ε j) (he j)
  refine ⟨T,ht,?_⟩
  intro P hp hlim
  have colors : ColorReturns (along T P) := by
    intro k q hq r c B
    obtain ⟨R,hR⟩ := one_request q hq r
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (eventually_gt_atTop B))
    obtain ⟨j,hj,ej⟩ := hs R N
    have hg := hT j
    rw [ej] at hg
    obtain ⟨h,hh,hpos,y,hy⟩ := hR _ hg (P j) c
    exact ⟨_,⟨j,h,hh,rfl⟩,lt_of_lt_of_le (hN j hj.le)
      (Nat.le_mul_of_pos_right _ hpos),y,hy⟩
  refine ⟨⟨?_,?_⟩,colors,colors.openReturns⟩
  · rintro ⟨j,h,hh,e⟩
    exact (Nat.mul_pos (hp j) ((T j).small h hh).1).ne e
  · intro B
    obtain ⟨n,hn,hB,_⟩ := colors (k := 1) (fun _ => id) (fun _ => .var)
      (fun _ => (0 : Fin 1)) B
    exact ⟨n,hn,hB⟩

end Witness
end
end

/-! ## Witness.Repeat -/

/-! Repeating a good word; no divisibility of the radix by the
length of the word is needed. -/
section
noncomputable section
namespace Witness
open Filter Finset

theorem via_along {T : ℕ → Tile} {P : ℕ → ℕ} {p : ℕ → Prop}
    (h : ∀ᶠ j in atTop, ∀ d ∈ (T j).moves, p (P j * d)) :
    ∀ᶠ n in via (along T P), p n := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp h
  refine via_iff.mpr ⟨(range J).sup (fun j => P j * (T j).len) + 1, ?_⟩
  rintro _ hn ⟨j,d,hd,rfl⟩
  by_cases hj : J ≤ j
  · exact hJ j hj d hd
  have hu := (Nat.mul_le_mul_left (P j) ((T j).small d hd).2.le).trans
    (le_sup (f := fun i => P i * (T i).len) (mem_range.mpr (lt_of_not_ge hj)))
  omega

/-- All pairs of a column from C and a row from R. -/
def grid (L : ℕ) (C R : Finset ℕ) : Finset ℕ :=
  (C ×ˢ R).image (fun z => L*z.1 + z.2)

theorem grid_card {L : ℕ} {C R : Finset ℕ} (hr : R ⊆ range L) :
    (grid L C R).card = C.card * R.card := by
  unfold grid
  rw [card_image_of_injOn,card_product]
  rintro ⟨i,j⟩ ha ⟨i',j'⟩ hb eq
  have h := mem_range.mp (hr (mem_product.mp ha).2)
  have h' := mem_range.mp (hr (mem_product.mp hb).2)
  change j < L at h
  change j' < L at h'
  change L*i+j = L*i'+j' at eq
  have er := congrArg (· % L) eq
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt h'] at er
  have ec := Nat.eq_of_mul_eq_mul_left (show 0 < L by omega)
    (show L*i = L*i' by omega)
  exact Prod.ext ec er

theorem grid_bound {L i j r : ℕ} (hi : i < r) (hj : j < L) :
    L*i+j < L*r := by
  exact lt_of_lt_of_le (Nat.add_lt_add_left hj (L*i))
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi)

namespace Tile
variable (T : Tile)
def copies (r : ℕ) := grid T.len (range (r / T.len)) T.good
def color (i : ℕ) := T.bit (i % T.len)

theorem copies_lt {i r : ℕ} (hi : i ∈ T.copies r) : i < r := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hi
  obtain ⟨ha,hb⟩ := mem_product.mp h
  exact (grid_bound (mem_range.mp ha) (mem_range.mp (T.inside hb))).trans_le
    (Nat.mul_div_le r T.len)

theorem copies_flip {i r d : ℕ} (hi : i ∈ T.copies r) (hd : d ∈ T.moves) :
    i+d < r ∧ T.color (i+d) = T.color i + 1 ∧ (i+d) / T.len = i / T.len := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hi
  obtain ⟨ha,hb⟩ := mem_product.mp h
  have h1 : b < T.len := mem_range.mp (T.inside hb)
  obtain ⟨h2,he⟩ := T.flip b hb d hd
  change T.len*a+b+d < r ∧ T.color (T.len*a+b+d) = T.color (T.len*a+b)+1 ∧
    (T.len*a+b+d)/T.len = (T.len*a+b)/T.len
  rw [Nat.add_assoc]
  refine ⟨(grid_bound (mem_range.mp ha) h2).trans_le (Nat.mul_div_le r T.len),?_,?_⟩
  · simpa only [color,Nat.mul_add_mod,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] using he
  · simp only [Nat.mul_add_div (show 0 < T.len by omega),Nat.div_eq_of_lt h1,Nat.div_eq_of_lt h2]

theorem copies_many {ε : ℝ} {r : ℕ} (ha : Accurate T ε) (he : 0 < ε)
    (hr : (T.len : ℝ) < ε*r) :
    (1-2*ε) * r < ((T.copies r).card : ℝ) := by
  unfold Accurate at ha
  rw [copies,grid_card T.inside,card_range,Nat.cast_mul]
  have hq : (T.len : ℝ) * (↑(r / T.len) : ℝ) ≤ r := by exact_mod_cast Nat.mul_div_le r T.len
  have hmod : (r % T.len : ℕ) < T.len := Nat.mod_lt _ (lt_of_lt_of_le (by decide) T.bound)
  have heq : (T.len : ℝ) * (↑(r / T.len) : ℝ) + ↑(r % T.len) = r := by
    exact_mod_cast Nat.div_add_mod r T.len
  have hl : (↑(r % T.len) : ℝ) < T.len := by exact_mod_cast hmod
  linarith [mul_le_mul_of_nonneg_left ha.le (Nat.cast_nonneg (α := ℝ) (r / T.len)),
    mul_le_mul_of_nonneg_left hq he.le]

end Tile
end Witness
end
end

/-! ## Witness.Clock -/

/-! Coordinates of the prescribed inverse limit. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Finset

/-- No normalization of the first period or bound on subsequent
ratios is imposed. The last field says the finite coordinates generate
the Borel sigma algebra. -/
structure Clock (X : Type*) [m : MeasurableSpace X] where
  R : Dyn X
  P : ℕ → ℕ
  positive : ∀ j, 0 < P j
  grows : Tendsto P atTop atTop
  divides : ∀ {i j}, i ≤ j → P i ∣ P j
  read : ℕ → X → ℕ
  measurable : ∀ j, Measurable (read j)
  bound : ∀ j x, read j x < P j
  compatible : ∀ {i j}, i ≤ j → ∀ x, read j x % P i = read i x
  rotates : ∀ j x, read j (R.act step x) = (read j x + 1) % P j
  generates : m = MeasurableSpace.generateFrom
    {A | ∃ j, ∃ B : Set ℕ, A = read j ⁻¹' B}

variable {X : Type*} [MeasurableSpace X]

theorem read_measure {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℕ} (hf : Measurable f) (B : Finset ℕ) (a : ℝ)
    (ha : ∀ i ∈ B, μ.real {x | f x = i} = a) :
    μ.real (f ⁻¹' (B : Set ℕ)) = B.card * a := by
  have h : f ⁻¹' (B : Set ℕ) = ⋃ i ∈ B, {x | f x = i} := by
    ext; simp
  rw [h,measureReal_biUnion_finset]
  · rw [sum_congr rfl ha,sum_const,nsmul_eq_mul]
  · intro i _ j _ hne
    exact Set.disjoint_left.mpr fun x hi hj => hne (Eq.trans (Eq.symm hi) hj)
  · exact fun _ _ => measurableSet_eq_fun hf measurable_const

namespace Clock
variable (C : Clock X)
theorem rotate (j n : ℕ) (x : X) :
    C.read j (advance C.R n x) = (C.read j x + n) % C.P j := by
  induction n with
  | zero => rw [advance_zero,id_eq,Nat.add_zero,Nat.mod_eq_of_lt (C.bound j x)]
  | succ n ih =>
    rw [advance_succ,C.rotates,ih,Nat.mod_add_mod,Nat.add_assoc]

theorem multiple {j n : ℕ} (h : C.P j ∣ n) (x : X) :
    C.read j (advance C.R n x) = C.read j x := by
  obtain ⟨k,rfl⟩ := h
  rw [C.rotate,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (C.bound j x)]

theorem equal_mass (j i : ℕ) (hi : i < C.P j) :
    C.R.measure.real {x | C.read j x = i} = C.R.measure.real {x | C.read j x = 0} := by
  have hm := measurableSet_eq_fun (C.measurable j) (measurable_const (a := i))
  rw [← (C.R.preserves (atTime i)).measureReal_preimage hm.nullMeasurableSet]
  congr 1
  ext x
  change C.read j (advance C.R i x) = i ↔ C.read j x = 0
  rw [C.rotate]
  have hx := C.bound j x
  by_cases h : C.read j x + i < C.P j
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : C.P j ≤ C.read j x + i),
      Nat.mod_eq_of_lt (by omega : C.read j x + i - C.P j < C.P j)]
    omega

theorem mass (j : ℕ) (B : Finset ℕ) (hB : B ⊆ range (C.P j)) :
    C.R.measure.real (C.read j ⁻¹' (B : Set ℕ)) = B.card / (C.P j : ℝ) := by
  have h := read_measure (C.measurable j) (range (C.P j)) _
    (fun i hi => C.equal_mass j i (mem_range.mp hi))
  have hu : C.read j ⁻¹' (range (C.P j) : Set ℕ) = Set.univ := by
    ext x; simp [C.bound j x]
  rw [hu,probReal_univ,card_range] at h
  rw [read_measure (C.measurable j) B _ (fun i hi => C.equal_mass j i (mem_range.mp (hB hi)))]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (C.positive j).ne')).mpr
  rw [mul_assoc,mul_comm _ (C.P j : ℝ),← h,mul_one]

end Clock
end Witness
end
end

/-! ## Witness.Circle -/

/-! The circle of circumference one, with its actual Haar probability. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

abbrev C1 := UnitAddCircle
abbrev Square := C1 × C1
abbrev m : Measure C1 := volume
abbrev area := m.prod m

instance circle_probability : IsProbabilityMeasure (volume : Measure C1) :=
  ⟨by rw [AddCircle.measure_univ]; simp⟩

def wrap : ℝ →+ C1 := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

@[fun_prop] theorem continuous_wrap : Continuous wrap := AddCircle.continuous_mk' 1

theorem wrap_one : wrap 1 = 0 := AddCircle.coe_period _

theorem wrap_mul (q : ℕ) (x : ℝ) : wrap (q*x) = q • wrap x := by
  rw [← nsmul_eq_mul,map_nsmul]

theorem wrap_small {t : ℝ} (h : |t| ≤ 1/2) : ‖wrap t‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff 1 (one_ne_zero : (1 : ℝ) ≠ 0)).mpr (by simpa using h)

theorem half_bound (t : C1) : ‖t‖ ≤ 1/2 := by
  simpa using AddCircle.norm_le_half_period 1 (x := t) one_ne_zero

theorem wrap_le (t : ℝ) : ‖wrap t‖ ≤ |t| := by
  rcases le_total |t| (1/2) with ht|ht
  · exact (wrap_small ht).le
  · exact (half_bound _).trans ht

theorem wrap_dist (a b : ℝ) : dist (wrap a) (wrap b) ≤ |a-b| := by
  rw [dist_eq_norm,← map_sub]
  exact wrap_le _

def rep (x : C1) : ℝ := (AddCircle.measurableEquivIco 1 (-(1/2)) x).val

@[fun_prop] theorem measurable_rep : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 (-(1/2))).measurable

theorem rep_wrap (x : C1) : wrap (rep x) = x := AddCircle.coe_equivIco (p := (1:ℝ)) (a := -(1/2))

theorem rep_range (x : C1) : -(1/2) ≤ rep x ∧ rep x < 1/2 := by
  have h : -(1/2) ≤ rep x ∧ rep x < -(1/2)+1 :=
    (AddCircle.measurableEquivIco 1 (-(1/2)) x).property
  exact ⟨h.1,by linarith [h.2]⟩

theorem rep_norm (x : C1) : |rep x| = ‖x‖ := by
  have h := wrap_small (abs_le.mpr ⟨(rep_range x).1,(rep_range x).2.le⟩)
  rwa [rep_wrap,eq_comm] at h

def half := wrap (1/2)
theorem half_norm : ‖half‖ = 1/2 := by
  rw [half,wrap_small] <;> norm_num

theorem half_twice : half + half = 0 := by
  rw [half,← map_add,add_halves,wrap_one]

theorem circle_scaling {q : ℕ} (h : 0 < q) : MeasurePreserving (fun x : C1 => q • x) m m := by
  rcases eq_or_lt_of_le (show 1 ≤ q from h) with h|h
  · subst q
    simp only [one_smul]
    exact MeasurePreserving.id m
  · exact (AddCircle.ergodic_nsmul (T := 1) h).1
end Witness.Torus
end
end

/-! ## Witness.Rotor -/

/-! Rotations and skew rotations on the circle and its Cartesian square. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

section
variable {X : Type*} [MeasurableSpace X] [AddCommGroup X] [MeasurableAdd₂ X]
  (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

def plus (a : X) : X ≃ᵐ X where
  toFun x := a+x
  invFun x := -a+x
  left_inv x := neg_add_cancel_left a x
  right_inv x := add_neg_cancel_left a x
  measurable_toFun := measurable_const.add measurable_id
  measurable_invFun := measurable_const.add measurable_id

def rotation (a : X) := ofMap μ (plus a) (measurePreserving_add_left μ a)

theorem rotate (a x : X) : (rotation μ a).act step x = a+x := by
  exact congrFun (ofMap_step μ (plus a) (measurePreserving_add_left μ a)) x
end

def rotor (a b : C1) (g : C(C1,ℝ)) :=
  skew m (rotation m a) (c := fun x => b + wrap (g x))
    ((show Continuous fun x => b + wrap (g x) by fun_prop).measurable)

theorem rotor_step (a b : C1) (g : C(C1,ℝ)) (p : Square) :
    (rotor a b g).act step p = (p.1+a,p.2+b+wrap (g p.1)) := by
  rw [rotor,skew_step,rotate]
  exact Prod.ext (add_comm _ _) (by dsimp only; abel)

def H (p : Square) := (p.1,p.2+half)

theorem H_preserves : MeasurePreserving H area area :=
  (MeasurePreserving.id m).prod (measurePreserving_add_right m half)

theorem H_twice : Function.Involutive H := by
  intro p
  simp [H,add_assoc,half_twice]

theorem H_commutes (a b : C1) (g : C(C1,ℝ)) :
    Function.Commute ((rotor a b g).act step) H := by
  intro p
  simp only [H,rotor_step]
  exact Prod.ext rfl (by dsimp only; abel)
end Witness.Torus
end
end

/-! ## Witness.InverseLimit -/

/-! The actual inverse limit of finite cyclic groups, endowed with
normalized Haar measure. A period may repeat and the first period
may equal one. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Set MeasurableSpace

structure Periods where
  P : ℕ → ℕ
  positive : ∀ i, 0 < P i
  grows : Tendsto P atTop atTop
  divides : ∀ {i j}, i ≤ j → P i ∣ P j

namespace Periods
variable (D : Periods)

instance nonzero (i : ℕ) : NeZero (D.P i) := ⟨(D.positive i).ne'⟩

abbrev Ambient := ∀ i : ℕ, ZMod (D.P i)

def reduce {i j : ℕ} (h : i ≤ j) := ZMod.castHom (D.divides h) (ZMod (D.P i))

def group : AddSubgroup D.Ambient where
  carrier := {x | ∀ i j (h : i ≤ j), D.reduce h (x j) = x i}
  zero_mem' _ _ _ := map_zero _
  add_mem' {_ _} ha hb i j h := (map_add _ _ _).trans (congrArg₂ (· + ·) (ha i j h) (hb i j h))
  neg_mem' {_} ha i j h := (map_neg _ _).trans (congrArg Neg.neg (ha i j h))

abbrev Limit := ↥D.group

theorem closed : IsClosed (D.group : Set D.Ambient) := by
  change IsClosed {x : D.Ambient | ∀ i j (h : i ≤ j), D.reduce h (x j) = x i}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
    isClosed_eq ((continuous_of_discreteTopology (f := D.reduce h)).comp (continuous_apply j))
      (continuous_apply i)

instance compact : CompactSpace D.Limit := isCompact_iff_compactSpace.mp D.closed.isCompact

def unit : D.Limit := ⟨fun _ => 1,fun _ _ _ => map_one _⟩

def haar : Measure D.Limit := Measure.addHaarMeasure ⊤

instance haar_prob : IsProbabilityMeasure D.haar where
  measure_univ := Measure.addHaarMeasure_self (K₀ := ⊤)

instance haar_inv : D.haar.IsAddLeftInvariant := by unfold haar; infer_instance

instance meas_add : MeasurableAdd₂ D.Limit := by
  constructor
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro i
  exact (((measurable_pi_apply i).comp measurable_subtype_coe).comp measurable_fst).add
    (((measurable_pi_apply i).comp measurable_subtype_coe).comp measurable_snd)

def addingOne : Dyn D.Limit := Torus.rotation D.haar D.unit

def read (i : ℕ) (x : D.Limit) := (x.val i).val

theorem read_meas (i : ℕ) : Measurable (D.read i) :=
  (Measurable.of_discrete (f := ZMod.val)).comp
    ((measurable_pi_apply i).comp measurable_subtype_coe)

theorem generates :
    (inferInstance : MeasurableSpace D.Limit) =
      generateFrom {A | ∃ i, ∃ B : Set ℕ, A = D.read i ⁻¹' B} := by
  let F := {A | ∃ i, ∃ B : Set ℕ, A = D.read i ⁻¹' B}
  apply le_antisymm
  · suffices h : @Measurable D.Limit D.Ambient (generateFrom F) _
        (fun x => x.val) from h.comap_le
    let _ : MeasurableSpace D.Limit := generateFrom F
    apply measurable_pi_iff.mpr
    intro i B _
    apply measurableSet_generateFrom
    refine ⟨i, (fun n : ℕ => (n : ZMod (D.P i))) ⁻¹' B,?_⟩
    ext x
    simp only [Set.mem_preimage,read,ZMod.natCast_zmod_val]
  · apply generateFrom_le
    rintro _ ⟨i,B,rfl⟩
    exact (Set.to_countable B).measurableSet.preimage (D.read_meas i)

/-- No invariant-measure or recurrence assumptions: every chain
of positive, unbounded, successively dividing periods is allowed. -/
def clock : Clock D.Limit where
  R := D.addingOne
  P := D.P
  positive := D.positive
  grows := D.grows
  divides := D.divides
  read := D.read
  measurable := D.read_meas
  bound _ x := ZMod.val_lt _
  compatible {i j} h x := by
    have he : D.reduce h (x.val j) = x.val i := x.property i j h
    rw [read,read,← he,reduce,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  rotates i x := by
    rw [addingOne,Torus.rotate]
    change (1 + x.val i).val = ((x.val i).val + 1) % D.P i
    rw [add_comm,ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod]
  generates := D.generates

theorem clock_step (x : D.Limit) : D.clock.R.act step x = D.unit + x :=
  Torus.rotate D.haar D.unit x

end Periods
end Witness
end
end

/-! ## Witness.Cylinder -/

/-! A generating increasing sequence of observations. The alphabet
need only be countable, and one may adjoin a common finite fiber. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Set MeasurableSpace
variable {X D E : Type*} [m : MeasurableSpace X]
def cylinders (q : ℕ → X → D) : Set (Set X) :=
  {A | ∃ j, ∃ B : Set D, A = q j ⁻¹' B}

structure Exhausts (q : ℕ → X → D) : Prop where
  refines : ∀ {j k : ℕ}, j ≤ k → ∃ u : D → D, q j = u ∘ q k
  generates : m = generateFrom (cylinders q)

namespace Exhausts
variable {q : ℕ → X → D} (h : Exhausts q)
include h

theorem algebra : IsSetAlgebra (cylinders q) where
  empty_mem := ⟨0,∅,rfl⟩
  compl_mem := by
    rintro s ⟨i,B,rfl⟩
    exact ⟨i,Bᶜ,rfl⟩
  union_mem := by
    rintro s t ⟨i,B,rfl⟩ ⟨j,A,rfl⟩
    obtain ⟨f,hf⟩ := h.refines (le_max_left i j)
    obtain ⟨g,hg⟩ := h.refines (le_max_right i j)
    refine ⟨max i j,f ⁻¹' B ∪ g ⁻¹' A,?_⟩
    rw [hf,hg]; rfl

theorem dense (μ : Measure X) [IsFiniteMeasure μ] : μ.MeasureDense (cylinders q) :=
  Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ h.algebra h.generates

theorem meas {A : Set X} (hA : A ∈ cylinders q) : MeasurableSet A := by
  rw [h.generates]
  exact measurableSet_generateFrom hA

theorem fiber [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
    [Countable D] :
    Exhausts (fun j (p : X × E) => (q j p.1,p.2)) := by
  constructor
  · intro j k hj
    obtain ⟨f,hf⟩ := h.refines hj
    exact ⟨Prod.map f id, by rw [hf]; rfl⟩
  · let S := cylinders (fun j (p : X × E) => (q j p.1,p.2))
    change (m.comap Prod.fst ⊔ (inferInstance : MeasurableSpace E).comap Prod.snd) =
      generateFrom S
    apply le_antisymm
    · apply sup_le
      · rw [h.generates,comap_generateFrom]
        apply generateFrom_le
        rintro A ⟨_,⟨j,B,rfl⟩,rfl⟩
        exact measurableSet_generateFrom ⟨j,Prod.fst ⁻¹' B,rfl⟩
      · rw [comap_eq_generateFrom]
        apply generateFrom_le
        rintro A ⟨B,_,rfl⟩
        exact measurableSet_generateFrom ⟨0,Prod.snd ⁻¹' B,rfl⟩
    · apply generateFrom_le
      rintro A ⟨j,B,rfl⟩
      have eq : (fun p : X × E => (q j p.1,p.2)) ⁻¹' B =
          ⋃ a ∈ B, ((q j ⁻¹' {a.1}) ×ˢ ({a.2} : Set E)) := by
        ext p
        simp [Set.mem_prod]
      rw [eq]
      exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
        (h.meas ⟨j,{a.1},rfl⟩).prod (measurableSet_singleton _)

end Exhausts

theorem cylinder_induction {q : ℕ → X → D} (hq : Exhausts q)
    {μ : Measure X} [IsFiniteMeasure μ] (P : Lp ℂ 2 μ → Prop)
    (hind : ∀ j B c, P (indicatorConstLp 2 (hq.meas ⟨j,B,rfl⟩) (measure_ne_top _ _) c))
    (ha : ∀ f g, P f → P g → P (f+g)) (hc : IsClosed {x | P x}) (f) : P f := by
  refine Lp.induction (by norm_num) P ?_ (by intros f g hf hg _; exact ha _ _) hc f
  intro c A hA hμ
  rw [Lp.simpleFunc.coe_indicatorConst]
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have he := (hq.dense μ).indicatorConstLp_subset_closure 2 c
  apply closure_minimal _ hc (he ⟨A,hA,hμ.ne,rfl⟩)
  rintro _ ⟨_,⟨j,B,rfl⟩,_,rfl⟩
  exact hind j B c

end Witness
end
end

/-! ## Witness.Pull -/

/-! Strong convergence of Koopman operators from eventually exact
pointwise convergence of every observation. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {J : X → X}

theorem pull_twice (hm : MeasurePreserving J μ μ) (hi : Function.Involutive J)
    (f : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving J hm (Lp.compMeasurePreserving J hm f) = f := by
  apply Lp.ext
  have h := Lp.coeFn_compMeasurePreserving f hm
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving J hm f) hm, hm.quasiMeasurePreserving.ae_eq_comp h]
      with x hx hy
  exact hx.trans (hy.trans (congrArg f (hi x)))

def pull (hm : MeasurePreserving J μ μ) (hi : Function.Involutive J) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  __ := Lp.compMeasurePreservingₗᵢ ℂ J hm
  invFun := Lp.compMeasurePreserving J hm
  left_inv := pull_twice hm hi
  right_inv := pull_twice hm hi

theorem pull_involutive (hm : MeasurePreserving J μ μ) (hi : Function.Involutive J) :
    Function.Involutive (pull hm hi) := pull_twice hm hi

theorem pull_ae (hm : MeasurePreserving J μ μ) (hi : Function.Involutive J)
    (f : Lp ℂ 2 μ) : ⇑(pull hm hi f) =ᵐ[μ] ⇑f ∘ J :=
  Lp.coeFn_compMeasurePreserving f hm

theorem koop_ae (T : Dyn X) (g : ZZ) (f : Lp ℂ 2 T.measure) :
    ⇑(T.koopmanRep g f) =ᵐ[T.measure] ⇑f ∘ T.act g :=
  Lp.coeFn_compMeasurePreserving f (T.preserves g)

theorem norm_integral (f : Lp ℂ 2 μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  simp_rw [← real_inner_self_eq_norm_sq,L2.inner_def]

instance via_countable (S : Set ℕ) : (via S).IsCountablyGenerated := by
  unfold via
  infer_instance

theorem bounded_tendsto [IsFiniteMeasure μ] {S : Set ℕ} {f : ℕ → Lp ℂ 2 μ} {g : Lp ℂ 2 μ}
    (M : ℝ) (hb : ∀ᶠ n in via S, ∀ᵐ x ∂μ, ‖f n x - g x‖ ≤ M)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) (via S) (𝓝 (g x))) :
    Tendsto f (via S) (𝓝 g) := by
  have ht : Tendsto (fun n => ∫ x, ‖f n x - g x‖^2 ∂μ) (via S)
      (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M^2)
    · exact .of_forall fun n =>
        ((Lp.aestronglyMeasurable (f n)).sub (Lp.aestronglyMeasurable g)).norm.pow 2
    · filter_upwards [hb] with n hn
      filter_upwards [hn] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    · exact integrable_const _
    · filter_upwards [h] with x hx
      simpa using ((hx.sub_const (g x)).norm.pow 2)
  rw [integral_zero] at ht
  have h1 : Tendsto (fun n => ‖f n - g‖^2) (via S) (𝓝 0) := by
    apply ht.congr'
    refine .of_forall fun n => ?_
    dsimp only
    rw [norm_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (f n) g] with x hx
    rw [hx]; rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h1.sqrt

end Witness
end
end

/-! ## Witness.TestFlip -/

/-! From a flip on a generating family of finite tests to a strong limit. -/
section
noncomputable section
namespace Witness
open Filter MeasureTheory Set
open scoped Topology
variable {X D : Type*} [MeasurableSpace X]

theorem strong_closed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Set ℕ) (U : Rep H) (V : H ≃ₗᵢ[ℂ] H) :
    IsClosed {x | Tendsto (fun n => U (atTime n) x) (via S) (𝓝 (V x))} := by
  apply isClosed_of_closure_subset
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx _ hp
  filter_upwards [Metric.tendsto_nhds.mp hy _ hp] with n hn
  let u := U (atTime n)
  change dist (u y) (V y) < _ at hn
  change dist (u x) (V x) < ε
  have ha := dist_triangle (u x) (u y) (V x)
  have hb := dist_triangle (u y) (V y) (V x)
  rw [u.isometry.dist_eq] at ha
  rw [V.isometry.dist_eq,dist_comm y x] at hb
  linarith

theorem strong_of_tests {T : Dyn X} {q : ℕ → X → D} (hq : Exhausts q)
    {J : X → X} (hm : MeasurePreserving J T.measure T.measure) (hi : Function.Involutive J)
    {S : Set ℕ}
    (h : ∀ j, ∀ᵐ x ∂T.measure, ∀ᶠ n in via S, q j (advance T n x) = q j (J x)) :
    StrongFlip T.koopmanRep (pull hm hi) S := by
  intro f
  refine cylinder_induction hq (fun x => Tendsto (fun n => T.koopmanRep (atTime n) x)
    (via S) (𝓝 (pull hm hi x))) ?_ ?_ (strong_closed _ _ _) f

  · intro j B c
    let A := q j ⁻¹' B
    let g := indicatorConstLp 2 (hq.meas ⟨j,B,rfl⟩) (measure_ne_top T.measure A) c
    let b := B.indicator (fun _ => c)
    have hg : ⇑g =ᵐ[T.measure] b ∘ q j := indicatorConstLp_coeFn
    have hb : ∀ d, ‖b d‖ ≤ ‖c‖ := by
      intro d
      by_cases e : d ∈ B <;> simp [b,e]
    have hu (n : ℕ) : ⇑(T.koopmanRep (atTime n) g) =ᵐ[T.measure]
        fun x => b (q j (advance T n x)) :=
      (koop_ae T (atTime n) g).trans ((T.preserves _).quasiMeasurePreserving.ae_eq_comp hg)
    have hv : ⇑(pull hm hi g) =ᵐ[T.measure] fun x => b (q j (J x)) :=
      (pull_ae hm hi g).trans (hm.quasiMeasurePreserving.ae_eq_comp hg)
    apply bounded_tendsto (‖c‖ + ‖c‖)
    · refine .of_forall fun n => ?_
      filter_upwards [hu n,hv] with x hx hy
      exact (norm_sub_le _ _).trans (add_le_add (hx ▸ hb _) (hy ▸ hb _))
    · filter_upwards [ae_all_iff.mpr hu,hv,h j] with x hx hy hz
      apply tendsto_const_nhds.congr'
      filter_upwards [hz] with n hn
      exact hy.trans ((congrArg b hn.symm).trans (hx n).symm)
  · intro f g hf hg
    simpa only [map_add] using hf.add hg
end Witness
end
end

/-! ## Witness.Budget -/

/-! Countable good sets, and almost sure eventual control. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

structure Budget (δ : ℕ → ℝ) (b : ℝ) : Prop where
  positive : ∀ j, 0 < δ j
  sum : Summable δ
  total : ∑' j, δ j < b

namespace Budget
variable {δ : ℕ → ℝ} {b : ℝ} (h : Budget δ b)
include h
theorem scale {c : ℝ} (hc : 0 < c) : Budget (fun j => c * δ j) (c*b) := by
  refine ⟨fun j => mul_pos hc (h.positive j),h.sum.mul_left _,?_⟩
  rw [tsum_mul_left]
  exact mul_lt_mul_of_pos_left h.total hc

theorem measure {E : ℕ → Set X} (hE : ∀ j, μ.real (E j) ≤ δ j) :
    ∑' j, μ (E j) < ENNReal.ofReal b := by
  have h0 := fun j => (h.positive j).le
  have hs : ENNReal.ofReal (∑' j, δ j) < ENNReal.ofReal b := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal ((h0 0).trans (h.sum.le_tsum 0 (fun j _ => h0 j)))]
    exact h.total
  refine lt_of_le_of_lt ?_ hs
  rw [ENNReal.ofReal_tsum_of_nonneg h0 h.sum]
  apply ENNReal.tsum_le_tsum
  intro j
  have hle := ENNReal.ofReal_le_ofReal (hE j)
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hle

theorem good {E : ℕ → Set X} (hM : ∀ j, MeasurableSet (E j))
    (hE : ∀ j, 1 - δ j ≤ μ.real (E j)) :
    1-b < μ.real (⋂ j, E j) ∧ (∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∈ E j) := by
  have hb := h.measure (μ := μ) (E := fun j => (E j)ᶜ) (fun j => by
    rw [measureReal_compl (hM j),probReal_univ]
    linarith [hE j])
  constructor
  · have hu := lt_of_le_of_lt (measure_iUnion_le (μ := μ) (fun j => (E j)ᶜ)) hb
    rw [← compl_iInter] at hu
    have hp := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hu
    rw [← measureReal_def,measureReal_compl (MeasurableSet.iInter hM),probReal_univ] at hp
    linarith
  · filter_upwards [ae_eventually_notMem (μ := μ) (s := fun j => (E j)ᶜ)
      (ne_of_lt (hb.trans_le le_top))] with x hx
    simpa using hx
end Budget

theorem budget_exists {b : ℝ} (hb : 0 < b) : ∃ δ, Budget δ b := by
  refine ⟨fun j : ℕ => b/4*(1/2)^j, fun j => by positivity,
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _,?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  linarith

end Witness
end
end

/-! ## Witness.Digit -/

/-! Uniform mixed-radix digits, and no carry on a finite segment. -/
section
noncomputable section
namespace Witness.Clock
open MeasureTheory Filter Finset
variable {X : Type*} [MeasurableSpace X] (C : Clock X)

def radix (j : ℕ) : ℕ := C.P (j+1) / C.P j
theorem factor (j : ℕ) : C.P j * C.radix j = C.P (j+1) :=
  Nat.mul_div_cancel' (C.divides (Nat.le_succ j))

theorem radix_pos (j : ℕ) : 0 < C.radix j :=
  Nat.pos_of_ne_zero fun h => by
    have e := C.factor j
    rw [h,mul_zero] at e
    exact (C.positive (j+1)).ne e

def digit (j : ℕ) (x : X) : ℕ := C.read (j+1) x / C.P j
theorem digit_lt (j : ℕ) (x : X) : C.digit j x < C.radix j :=
  Nat.div_lt_of_lt_mul ((C.bound (j+1) x).trans_eq (C.factor j).symm)

theorem digit_meas (j : ℕ) : Measurable (C.digit j) :=
  (measurable_of_countable (fun a => a / C.P j)).comp (C.measurable (j+1))

theorem split (j : ℕ) (x : X) :
    C.read (j+1) x = C.P j * C.digit j x + C.read j x := by
  rw [← C.compatible (Nat.le_succ j) x]
  exact (Nat.div_add_mod _ _).symm

theorem digit_mass (j : ℕ) (B : Finset ℕ) (hb : B ⊆ range (C.radix j)) :
    C.R.measure.real (C.digit j ⁻¹' (B : Set ℕ)) = B.card / (C.radix j : ℝ) := by
  let A := grid (C.P j) B (range (C.P j))
  have hA : A ⊆ range (C.P (j+1)) := by
    intro i hi
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb'⟩ := mem_product.mp hp
    exact mem_range.mpr ((grid_bound (mem_range.mp (hb ha)) (mem_range.mp hb')).trans_eq
      (C.factor j))
  have eq : C.digit j ⁻¹' (B : Set ℕ) = C.read (j+1) ⁻¹' (A : Set ℕ) := by
    ext x
    constructor
    · intro h
      exact mem_image.mpr ⟨(C.digit j x,C.read j x),
        mem_product.mpr ⟨h,mem_range.mpr (C.bound j x)⟩,(C.split j x).symm⟩
    · intro h
      obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp h
      obtain ⟨ha,hb'⟩ := mem_product.mp hp
      change C.P j*a+b = C.read (j+1) x at he
      change C.read (j+1) x / C.P j ∈ B
      rw [← he,Nat.mul_add_div (C.positive j),Nat.div_eq_of_lt (mem_range.mp hb'),Nat.add_zero]
      exact ha
  rw [eq,C.mass _ _ hA]
  unfold A
  rw [grid_card (Finset.Subset.refl _),card_range,← C.factor j,Nat.cast_mul,Nat.cast_mul]
  have hp : (C.P j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.positive j).ne'
  have hr : (C.radix j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.radix_pos j).ne'
  field_simp

theorem no_carry {j k n : ℕ} {x : X} (h : C.read j x+n < C.P j) (hj : j ≤ k) :
    C.read k x+n < C.P k := by
  obtain ⟨q,hq⟩ := C.divides hj
  have hu := Nat.div_lt_of_lt_mul ((C.bound k x).trans_eq hq)
  rw [← C.compatible hj x] at h
  have ht := grid_bound hu h
  rw [← Nat.add_assoc,Nat.div_add_mod,← hq] at ht
  exact ht

theorem unchanged {j k n : ℕ} {x : X} (h : C.read j x+n < C.P j) (hj : j ≤ k) :
    C.digit k (advance C.R n x) = C.digit k x := by
  have hl := C.no_carry h hj
  have hu := C.no_carry h (hj.trans (Nat.le_succ k))
  rw [digit,C.rotate,Nat.mod_eq_of_lt hu,C.split k x,Nat.add_assoc,
      Nat.mul_add_div (C.positive k),Nat.div_eq_of_lt hl,Nat.add_zero]
end Witness.Clock
end
end

/-! ## Witness.Cocycle -/

/-! The cocycle is a limit of coboundaries. Its value on the
exceptional infinite carry does not enter the finite computations. -/
section
noncomputable section
namespace Witness.Clock
open MeasureTheory Filter Finset
open scoped Classical
variable {X : Type*} [MeasurableSpace X] (C : Clock X) (T : ℕ → Tile)

def word (j : ℕ) (x : X) : ZMod 2 := (T j).color (C.digit j x)

def label (m : ℕ) (x : X) : ZMod 2 := ∑ j ∈ range m, C.word T j x

theorem label_meas (m : ℕ) : Measurable (C.label T m) := by
  unfold label word
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_of_countable (T i).color).comp (C.digit_meas i)

def changeBit (m : ℕ) (x : X) : ZMod 2 :=
  C.label T m (C.R.act step x) - C.label T m x

def chi (x : X) : ZMod 2 := if ∀ᶠ m in atTop, C.changeBit T m x = 1 then 1 else 0

theorem chi_meas : Measurable (C.chi T) := by
  apply Measurable.ite _ measurable_const measurable_const
  have eq : {x | ∀ᶠ m in atTop, C.changeBit T m x = 1} =
      ⋃ n : ℕ, ⋂ m ≥ n, {x | C.changeBit T m x = 1} := by
    ext; simp [eventually_atTop]
  rw [eq]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => measurableSet_eq_fun ?_ measurable_const
  exact ((C.label_meas T m).comp (C.R.preserves step).measurable).sub (C.label_meas T m)

theorem chi_exact {j : ℕ} {x : X} (h : C.read j x+1 < C.P j) :
    C.chi T x = C.changeBit T j x := by
  have he : ∀ᶠ m in atTop, C.changeBit T m x = C.changeBit T j x := by
    filter_upwards [eventually_ge_atTop j] with m hm
    unfold changeBit label
    rw [← sum_sub_distrib,← sum_sub_distrib]
    symm
    refine sum_subset (range_mono hm) (fun k _ hk => ?_)
    have hu := C.unchanged h (show j ≤ k by simpa using hk)
    change C.digit k (C.R.act step x) = _ at hu
    simp [word,hu]
  unfold chi
  split
  next h1 => exact (h1.and he).exists.choose_spec.1.symm.trans (h1.and he).exists.choose_spec.2
  next h1 =>
    have hn : C.changeBit T j x ≠ 1 := fun e => h1 (he.mono fun _ hm => hm.trans e)
    exact (show ∀ a : ZMod 2, a ≠ 1 → 0 = a by decide) _ hn

end Witness.Clock
end
end

/-! ## Witness.Coin -/

/-! The two-point fiber with its uniform law. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter
def coin : Measure (ZMod 2) := (2 : ENNReal)⁻¹ • Measure.count

instance coin_prob : IsProbabilityMeasure coin where
  measure_univ := by
    rw [coin,Measure.smul_apply,smul_eq_mul,Measure.count_univ,
        ENat.card_eq_coe_fintype_card,ZMod.card]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

instance coin_inv : coin.IsAddLeftInvariant := by
  unfold coin
  infer_instance

theorem coin_point (a : ZMod 2) : coin.real {a} = 1/2 := by
  rw [measureReal_def,coin,Measure.smul_apply,smul_eq_mul,Measure.count_singleton]
  norm_num

variable {X : Type*} [MeasurableSpace X]

def swap (p : X × ZMod 2) : X × ZMod 2 := (p.1,1+p.2)

omit [MeasurableSpace X] in
theorem swap_twice : Function.Involutive (swap (X := X)) := by
  rintro ⟨x,e⟩
  exact Prod.ext rfl ((show ∀ e : ZMod 2, 1+(1+e)=e by decide) e)

theorem swap_measure (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving swap (μ.prod coin) (μ.prod coin) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_left coin 1)

theorem skew_swap (T : Dyn X) {c : X → ZMod 2} (hc : Measurable c) (p : X × ZMod 2) :
    (skew coin T hc).act step (swap p) = swap ((skew coin T hc).act step p) := by
  simp [skew_step,swap,add_left_comm]

end Witness
end
end

/-! ## Witness.OdoFlip -/

/-! The exact flip on a good digit, with no exceptional points. -/
section
noncomputable section
namespace Witness.Clock
open MeasureTheory Filter Finset
variable {X : Type*} [MeasurableSpace X] (C : Clock X) (T : ℕ → Tile)

def Q : Dyn (X × ZMod 2) := skew coin C.R (C.chi_meas T)

theorem telescope {j n : ℕ} {x : X} (a : ZMod 2) (h : C.read j x+n < C.P j) :
    advance (C.Q T) n (x,a) =
    (advance C.R n x,C.label T j (advance C.R n x) - C.label T j x + a) := by
  induction n with
  | zero => simp [advance_zero]
  | succ n ih =>
    have hl : C.read j x+n < C.P j := by omega
    have hh : C.read j (advance C.R n x) + 1 < C.P j := by
      rw [C.rotate,Nat.mod_eq_of_lt hl]; omega
    rw [advance_succ,ih hl,Q,skew_step,advance_succ]
    simp only [C.chi_exact T hh,changeBit]
    congr 1
    abel

def good (j : ℕ) := C.digit j ⁻¹' ((T j).copies (C.radix j) : Set ℕ)

theorem good_meas (j : ℕ) : MeasurableSet (C.good T j) :=
  (C.digit_meas j) (Set.toFinite _).measurableSet

theorem good_mass {j : ℕ} {ε : ℝ} (ha : Accurate (T j) ε)
    (he : 0 < ε) (hr : ((T j).len : ℝ) < ε * C.radix j) :
    1-2*ε < C.R.measure.real (C.good T j) := by
  unfold good
  rw [C.digit_mass j _ (fun _ h => mem_range.mpr ((T j).copies_lt h))]
  exact (lt_div_iff₀ (Nat.cast_pos.mpr (C.radix_pos j))).mpr ((T j).copies_many ha he hr)

theorem fixed_label (j d : ℕ) (x : X) :
    C.label T j (advance C.R (C.P j*d) x) = C.label T j x := by
  apply sum_congr rfl
  intro i hi
  have e := C.multiple (j := i+1) (dvd_mul_of_dvd_left
    (C.divides (show i+1 ≤ j from mem_range.mp hi)) d) x
  simp only [word,digit,e]

theorem flip {j d : ℕ} {x : X} (hx : x ∈ C.good T j)
    (hd : d ∈ (T j).moves) (a : ZMod 2) :
    advance (C.Q T) (C.P j*d) (x,a) = (advance C.R (C.P j*d) x,1+a) := by
  obtain ⟨hlt,hb,_⟩ := (T j).copies_flip (i := C.digit j x) (r := C.radix j) hx hd
  have h : C.read (j+1) x + C.P j*d < C.P (j+1) := by
    have he := grid_bound hlt (C.bound j x)
    rw [C.split j x,add_right_comm,← Nat.mul_add,← C.factor j]
    exact he
  have hv : C.digit j (advance C.R (C.P j*d) x) = C.digit j x + d := by
    rw [digit,C.rotate,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ (C.positive j)]
    rfl
  rw [C.telescope T a h]
  have he : C.label T (j+1) (advance C.R (C.P j*d) x) = C.label T (j+1) x + 1 := by
    have hu := C.fixed_label T j d x
    unfold label at *
    rw [sum_range_succ,sum_range_succ,hu,word,hv,hb,word,add_assoc]
  rw [he,add_sub_cancel_left]
end Witness.Clock
end
end

/-! ## Witness.OdoAvoid -/

/-! One set for every move, not a family depending on the move. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Set

/-- Common requirements on the subsequence of periods. -/
structure Placed {X : Type*} [MeasurableSpace X] (C : Clock X) (T : ℕ → Tile)
    (ε : ℕ → ℝ) (η : ℝ) : Prop where
  budget : Budget ε η
  accurate : ∀ j, Accurate (T j) (ε j)
  room : ∀ j, ((T j).len : ℝ) < ε j * C.radix j

variable {X : Type*} [MeasurableSpace X] {C : Clock X} {T : ℕ → Tile}
    {ε : ℕ → ℝ} {η : ℝ}

theorem Placed.many (h : Placed C T ε η) :
    1-2*η < C.R.measure.real (⋂ j, C.good T j) ∧
    (∀ᵐ x ∂C.R.measure, ∀ᶠ j in atTop, x ∈ C.good T j) :=
  (h.budget.scale (by norm_num : (0 : ℝ) < 2)).good (C.good_meas T)
    (fun j => (C.good_mass T (h.accurate j) (h.budget.positive j) (h.room j)).le)

theorem Placed.avoids (h : Placed C T ε η) :
    ∃ A, Avoids (C.Q T) (along T C.P) η A := by
  refine ⟨(⋂ j, C.good T j) ×ˢ {0},
    (MeasurableSet.iInter (C.good_meas T)).prod (measurableSet_singleton _),?_,?_⟩
  · change 1/2 - η < (C.R.measure.prod coin).real _
    rw [measureReal_prod_prod,coin_point]
    linarith [h.many.1]

  · rintro _ ⟨j,d,hd,rfl⟩
    apply eq_empty_of_forall_notMem
    rintro ⟨x,a⟩ ⟨⟨hx,ha⟩,hb⟩
    change a = 0 at ha
    replace hb := hb.2
    change (advance (C.Q T) (C.P j * d) (x,a)).2 = 0 at hb -- fiber
    rw [C.flip T (mem_iInter.mp hx j) hd a,ha] at hb
    exact (show (1 : ZMod 2) + 0 ≠ 0 by decide) hb

theorem Placed.eventual (h : Placed C T ε η) (k : ℕ) :
    ∀ᵐ p ∂(C.Q T).measure, ∀ᶠ n in via (along T C.P),
      (C.read k (advance (C.Q T) n p).1,(advance (C.Q T) n p).2) =
      (C.read k (swap p).1,(swap p).2) := by
  have hm : MeasurePreserving Prod.fst (C.Q T).measure C.R.measure :=
    measurePreserving_fst (ν := coin)
  filter_upwards [hm.quasiMeasurePreserving.ae h.many.2] with p hp
  apply via_along
  filter_upwards [hp,eventually_ge_atTop k] with j hj hk
  intro d hd
  rw [C.flip T hj hd p.2]
  exact Prod.ext (C.multiple (dvd_mul_of_dvd_left (C.divides hk) d) p.1) rfl
end Witness
end
end

/-! ## Witness.OdoStrong -/

section
noncomputable section
namespace Witness
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {C : Clock X} {T : ℕ → Tile}
    {ε : ℕ → ℝ} {η : ℝ}

theorem Clock.exhausts (C : Clock X) : Exhausts C.read :=
  ⟨fun {i _} h => ⟨fun a => a % C.P i,funext fun x => (C.compatible h x).symm⟩,C.generates⟩

theorem Placed.strong (h : Placed C T ε η) :
    StrongFlip (C.Q T).koopmanRep (pull (swap_measure C.R.measure) swap_twice) (along T C.P) :=
  strong_of_tests C.exhausts.fiber (T := C.Q T) (swap_measure C.R.measure) swap_twice h.eventual

theorem Placed.rigid (h : Placed C T ε η) :
    RigidDoubles (C.Q T).koopmanRep (along T C.P) :=
  h.strong.doubles (pull_involutive _ _)
end Witness
end
end

/-! ## Witness.OdoErgodic -/

/-! Uniqueness of the invariant probability on the prescribed inverse limit. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X]

def UniqueLaw (T : Dyn X) : Prop :=
  ∀ (ν : Measure X), IsProbabilityMeasure ν → MeasurePreserving (T.act step) ν ν →
    ν = T.measure

def generator (T : Dyn X) : X ≃ᵐ X where
  toFun := T.act step
  invFun := T.act step⁻¹
  left_inv := undo T step
  right_inv x := by simpa using undo T step⁻¹ x
  measurable_toFun := (T.preserves step).measurable
  measurable_invFun := (T.preserves step⁻¹).measurable

theorem UniqueLaw.ergodic {T : Dyn X} (hu : UniqueLaw T) :
    Ergodic (T.act step) T.measure := by
  refine Ergodic.of_preimage_eq (T.preserves _) ?_
  intro s hs he
  rw [eventuallyEmptyOrUniv_iff',ae_eq_empty,ae_eq_univ]
  by_cases hz : T.measure s = 0
  · exact Or.inl hz
  right
  have hp := (T.preserves step).restrict_preimage hs
  rw [he] at hp
  let ν := (T.measure s)⁻¹ • T.measure.restrict s
  have hν : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
        univ_inter,ENNReal.inv_mul_cancel hz (measure_ne_top _ _)]
  have heq := hu ν hν (hp.smul_measure _)
  rw [← heq]
  simp [ν,Measure.smul_apply,Measure.restrict_apply hs.compl]

theorem Clock.unique (C : Clock X) : UniqueLaw C.R := by
  classical
  intro ν hν hm
  change MeasurePreserving (generator C.R) ν ν at hm
  let D : Clock X := { C with R := ofMap ν (generator C.R) hm,
                               rotates := fun j x => by rw [ofMap_step]; exact C.rotates j x }
  have hpi : IsPiSystem (cylinders C.read) :=
    fun _ hs _ ht _ => C.exhausts.algebra.inter_mem hs ht
  refine ext_of_generate_finite _ C.exhausts.generates hpi ?_ (by simp)
  rintro _ ⟨j,B,rfl⟩
  let A := (Finset.range (C.P j)).filter (· ∈ B)
  have ha : A ⊆ Finset.range (C.P j) := Finset.filter_subset _ _
  have he : C.read j ⁻¹' B = C.read j ⁻¹' (A : Set ℕ) := by
    ext x; simp [A,C.bound j x]
  rw [he,← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  exact (D.mass j A ha).trans (C.mass j A ha).symm

end Witness
end
end

/-! ## Witness.Kronecker -/

/-! Kronecker factors: a factor with sigma algebra generated by unit
eigenfunctions, through which every full complex L² eigenfunction
factors modulo null sets. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Set MeasurableSpace
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]

def characterSets (T : Dyn Y) : Set (Set Y) := {A |
  ∃ (f : Y → ℂ) (z : ℂ), Measurable f ∧ (∀ y, ‖f y‖ = 1) ∧ ‖z‖ = 1 ∧
    (∀ᵐ y ∂T.measure, f (T.act step y) = z * f y) ∧
    ∃ B : Set ℂ, MeasurableSet B ∧ A = f ⁻¹' B}

def DiscreteSpectrum (T : Dyn Y) : Prop := mY = generateFrom (characterSets T)

structure Kronecker (T : Dyn X) (R : Dyn Y) (π : X → Y) : Prop where
  law : MeasurePreserving π T.measure R.measure
  intertwines : ∀ᵐ x ∂T.measure, π (T.act step x) = R.act step (π x)
  generated : DiscreteSpectrum R
  maximal : ∀ f, Eigen T.koopmanRep f → ∃ g : Y → ℂ, Measurable g ∧
    ⇑f =ᵐ[T.measure] g ∘ π

theorem characterSets_le (T : Dyn Y) : generateFrom (characterSets T) ≤ mY := by
  apply generateFrom_le
  rintro _ ⟨f,z,hf,_,_,_,B,hB,rfl⟩
  exact hB.preimage hf

theorem Clock.discrete (C : Clock X) : DiscreteSpectrum C.R := by
  classical
  apply le_antisymm _ (characterSets_le C.R)
  apply le_trans (le_of_eq C.exhausts.generates)
  apply generateFrom_le
  rintro _ ⟨j,B,rfl⟩
  let z := Complex.exp (2 * Real.pi * Complex.I / C.P j)
  have hz : IsPrimitiveRoot z (C.P j) :=
    Complex.isPrimitiveRoot_exp _ (C.positive j).ne'
  have hn := hz.norm'_eq_one (C.positive j).ne'
  let f := fun x => z ^ C.read j x
  let D := B ∩ Set.Iio (C.P j)
  refine measurableSet_generateFrom ⟨f,z,
    (measurable_of_countable (fun i : ℕ => z ^ i)).comp (C.measurable j),
    (fun x => by simp [f,norm_pow,hn]),hn,.of_forall (fun x => ?_),
    (fun i : ℕ => z ^ i) '' D,((Set.to_countable D).image _).measurableSet,?_⟩
  · unfold f
    rw [C.rotates, hz.eq_orderOf,pow_mod_orderOf,pow_succ']
  · ext x
    constructor
    · intro hx
      exact ⟨C.read j x,⟨hx,C.bound j x⟩,rfl⟩
    · rintro ⟨i,⟨hi,hi'⟩,he⟩
      change C.read j x ∈ B
      exact (hz.pow_inj hi' (C.bound j x) he) ▸ hi
end Witness
end
end

/-! ## Witness.Halves -/

/-! A Borel choice of one point of each two-point fiber. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def halve (z : C1) := wrap (rep z / 2)
@[fun_prop] theorem halve_meas : Measurable halve :=
  continuous_wrap.measurable.comp (measurable_rep.div_const _)

theorem halve_double (z : C1) : (2:ℕ) • halve z = z := by
  rw [two_smul,halve,← map_add,add_halves,rep_wrap]

theorem two_torsion (z : C1) (h : (2:ℕ) • z = 0) : z = 0 ∨ z = half := by
  rw [two_smul,← rep_wrap z,← map_add] at h
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
  rw [zsmul_eq_mul,mul_one] at hn
  obtain ⟨hl,hu⟩ := rep_range z
  have h1 : (-1 : ℤ) ≤ n := by exact_mod_cast (show (-1:ℝ) ≤ n by linarith)
  have h2 : n < (1 : ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
  rcases (show n = 0 ∨ n = -1 by omega) with rfl|rfl
  · left
    norm_num at hn
    rw [← rep_wrap z,show rep z = 0 by linarith,map_zero]
  · right
    norm_num at hn
    rw [← rep_wrap z,show rep z = -(1/2) by linarith,map_neg]
    exact neg_eq_iff_add_eq_zero.mpr half_twice

theorem halves {x y : C1} (h : (2:ℕ) • x = (2:ℕ) • y) : x = y ∨ x = y + half := by
  rcases two_torsion (x-y) (by rw [smul_sub,h,sub_self]) with he|he
  · exact Or.inl (sub_eq_zero.mp he)
  · exact Or.inr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))

def quotient (θ : C1 → C1) (p : Square) := (p.1,(2:ℕ) • p.2 - θ p.1)
def choosePoint (θ : C1 → C1) (p : Square) : Square := (p.1,halve (p.2+θ p.1))

variable {θ : C1 → C1}

@[fun_prop] theorem quotient_meas (h : Measurable θ) : Measurable (quotient θ) := by
  unfold quotient; fun_prop

@[fun_prop] theorem choosePoint_meas (h : Measurable θ) : Measurable (choosePoint θ) := by
  unfold choosePoint; fun_prop

theorem preimages (θ : C1 → C1) (p : Square) :
    p = choosePoint θ (quotient θ p) ∨ p = H (choosePoint θ (quotient θ p)) := by
  have he : (2:ℕ) • p.2 = (2:ℕ) • (choosePoint θ (quotient θ p)).2 := by
    simp only [choosePoint,quotient,halve_double,sub_add_cancel]
  exact (halves he).imp (Prod.ext rfl) (Prod.ext rfl)

theorem quotient_half (θ : C1 → C1) (p : Square) :
    quotient θ (H p) = quotient θ p := by
  simp [H,quotient,smul_add,two_smul,half_twice]
end Witness.Torus
end
end

/-! ## Witness.Concepts -/

/-! Concrete tests used to state the two distal clauses.
These definitions are independent of the selection of return times. -/
section
noncomputable section
namespace Witness
open MeasureTheory
variable {X Y : Type*}

structure Sheets (J : X → X) (π : X → Y) : Prop where
  onto : Function.Surjective π
  free : ∀ x, J x ≠ x
  fibers : ∀ x y, π x = π y ↔ x = y ∨ x = J y

variable [MeasurableSpace X] [MeasurableSpace Y]

def PurePoint (T : Dyn X) : Prop :=
  (Submodule.span ℂ {f | ∃ z : ℂ, T.koopmanRep step f = z • f}).topologicalClosure = ⊤

section
variable [TopologicalSpace Y] [AddCommGroup Y]

/-- Rank two in the explicit compact skew-product presentation. -/
structure RankTwo (T : Dyn (X × Y)) (R : Dyn X) (ν : Measure Y) : Prop where
  ergodic : Ergodic (T.act step) T.measure
  base_ergodic : Ergodic (R.act step) R.measure
  base_spectrum : DiscreteSpectrum R
  compact : CompactSpace Y
  metrizable : TopologicalSpace.MetrizableSpace Y
  group : IsTopologicalAddGroup Y
  borel : BorelSpace Y
  normalized : IsProbabilityMeasure ν
  invariant : ν.IsAddLeftInvariant
  product : T.measure = R.measure.prod ν
  extension : ∃ c : X → Y, Measurable c ∧ ∀ p, T.act step p = (R.act step p.1,c p.1 + p.2)
  not_rank_one : ¬ PurePoint T

end

namespace Torus

variable [TopologicalSpace X]

def AllOrbits (T : Dyn X) := ∀ x, DenseRange fun g => T.act g x

def Distal (T : Dyn Square) : Prop :=
  ∀ p q : Square, p ≠ q → ∃ r : ℝ, 0 < r ∧ ∀ n : ZZ, r ≤ dist (T.act n p) (T.act n q)

abbrev Cover := ℝ × ℝ
def project (p : Cover) : Square := (wrap p.1,wrap p.2)

def AnalyticLift (f : Square → Square) : Prop :=
  ∃ F : Cover → Cover, (∀ x, AnalyticAt ℝ F x) ∧ ∀ x, project (F x) = f (project x)

def AnalyticDiffeomorphism (T : Dyn Square) : Prop :=
  (∃ R : Square ≃ₜ Square, ⇑R = T.act step ∧ ⇑R.symm = T.act step⁻¹) ∧
  AnalyticLift (T.act step) ∧ AnalyticLift (T.act step⁻¹)

end Torus
end Witness
end
end

/-! ## Witness.Arbitrary -/

/-! No universe restriction or metrizability is needed for the
compact-cover argument. -/
section
namespace Witness
universe v

def AllOpenReturns (S : Set ℕ) : Prop :=
  ∀ {k : ℕ} (q : Fin k → Time), (∀ i, Admissible (q i)) →
  ∀ {X : Type v} [TopologicalSpace X] [CompactSpace X] [Nonempty X] (R : X ≃ₜ X),
    (∀ x, Dense (Set.range (fun n : ℤ => (R ^ n) x))) →
    ∀ W : Set X, IsOpen W → W.Nonempty → ∀ B : ℕ,
      ∃ n ∈ S, B < n ∧ ∃ x ∈ W, ∀ i, (R ^ q i n) x ∈ W

theorem ColorReturns.allOpenReturns {S : Set ℕ} (h : ColorReturns S) : AllOpenReturns.{v} S := by
  classical
  intro k q hq X _ _ _ R hR W ho hW B
  let U := fun n : ℤ => (R ^ n) ⁻¹' W
  have cover : Set.univ ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨_, ⟨n, rfl⟩, hx⟩ := (hR x).exists_mem_open ho hW
    exact Set.mem_iUnion.mpr ⟨n, hx⟩
  obtain ⟨D, hD⟩ := isCompact_univ.elim_finite_subcover U
    (fun n => ho.preimage (R ^ n).continuous) cover
  obtain ⟨x, _⟩ := hW
  have hch (a : ℤ) : ∃ i : D, (R ^ i.val) ((R ^ a) x) ∈ W := by
    obtain ⟨d, hd, hx⟩ := Set.mem_iUnion₂.mp (hD (Set.mem_univ ((R ^ a) x)))
    exact ⟨⟨d, hd⟩, hx⟩
  choose col hcol using hch
  let e := Fintype.equivFin D
  obtain ⟨n, hn, hB, a, ha⟩ := h q hq (fun a => e (col a)) B
  refine ⟨n, hn, hB, _, hcol a, fun i => ?_⟩
  have hc := hcol (a + q i n)
  rw [e.injective (ha i)] at hc
  rw [← Homeomorph.mul_apply, ← zpow_add] at hc
  rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add,
    show q i n + (col a).val + a = (col a).val + (a + q i n) by abel]
  exact hc

end Witness
end

/-! ## Mixing.CyclicSpectral -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/








/-! # The commutative operator algebra of a unitary representation -/

section

open Filter Set WeakDual
open scoped ComplexConjugate InnerProductSpace IsMulCommutative Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable section

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- The bounded operators in the norm-closed unital star algebra generated by the action. -/
def spectralAlgebra : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (StarAlgebra.adjoin ℂ (Set.range (linearRepresentation U))).topologicalClosure

theorem linearRepresentation_star (g : G) :
    star (linearRepresentation U g) = linearRepresentation U g⁻¹ := by
  change (U g : H →L[ℂ] H).adjoint = (U g⁻¹ : H →L[ℂ] H)
  rw [LinearIsometryEquiv.adjoint_eq_symm, map_inv]
  rfl

omit [CompleteSpace H] in
theorem linearRepresentation_commute (a b : G) :
    Commute (linearRepresentation U a) (linearRepresentation U b) := by
  change linearRepresentation U a * linearRepresentation U b =
    linearRepresentation U b * linearRepresentation U a
  rw [← map_mul, ← map_mul, mul_comm' a b]

instance spectralAlgebra_isMulCommutative : IsMulCommutative (spectralAlgebra U) := by
  let _ : IsMulCommutative (StarAlgebra.adjoin ℂ (Set.range (linearRepresentation U))) := by
    apply StarAlgebra.isMulCommutative_adjoin
    · rintro _ ⟨g, rfl⟩
      exact ⟨linearRepresentation_star U g ▸ linearRepresentation_commute U g⁻¹ g⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact linearRepresentation_commute U a b
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      rw [linearRepresentation_star]
      exact linearRepresentation_commute U a b⁻¹
  unfold spectralAlgebra
  infer_instance

instance spectralAlgebra_cstarAlgebra : CStarAlgebra (spectralAlgebra U) :=
  StarSubalgebra.cstarAlgebra _ (h_closed := StarSubalgebra.isClosed_topologicalClosure _)

instance spectralAlgebra_commCStarAlgebra : CommCStarAlgebra (spectralAlgebra U) := inferInstance

/-- The original unitary operators take values in their generated C⋆-algebra. -/
def spectralGenerator : G →* spectralAlgebra U where
  toFun g := ⟨linearRepresentation U g,
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)⟩
  map_one' := Subtype.ext (by
    change linearRepresentation U 1 = 1
    ext x
    change U 1 x = x
    rw [map_one]
    rfl)
  map_mul' a b := Subtype.ext (map_mul (linearRepresentation U) a b)

theorem spectralGenerator_star (g : G) :
    star (spectralGenerator U g) = spectralGenerator U g⁻¹ :=
  Subtype.ext (linearRepresentation_star U g)

/-- The compact Gelfand spectrum of the operator algebra. -/
abbrev RepresentationSpectrum := characterSpace ℂ (spectralAlgebra U)

/-- The inverse Gelfand transform, interpreted as a bounded Hilbert-space operator. -/
def spectralCalculus : C(RepresentationSpectrum U, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (StarSubalgebra.subtype (spectralAlgebra U)).comp
    (gelfandStarTransform (spectralAlgebra U)).symm.toStarAlgHom

/-- Evaluation of a spectrum point on the original generators gives a unitary character. -/
def spectralPointCharacter (z : RepresentationSpectrum U) : G →* Circle where
  toFun g := ⟨z (spectralGenerator U g), by
    apply mem_sphere_zero_iff_norm.mpr
    let f := gelfandStarTransform (spectralAlgebra U)
    have he : conj (z (spectralGenerator U g)) * z (spectralGenerator U g) = 1 := by
      have h : star (spectralGenerator U g) * spectralGenerator U g = 1 := by
        rw [spectralGenerator_star, ← map_mul, inv_mul_cancel, map_one]
      have hEval (a : spectralAlgebra U) : f a z = z a := rfl
      have heq := congrArg (fun a : spectralAlgebra U => f a z) h
      simpa only [map_mul, map_star, map_one, ContinuousMap.mul_apply, ContinuousMap.star_apply,
        ContinuousMap.one_apply, Complex.star_def, hEval] using heq
    have hn := congrArg norm he
    rw [norm_mul, Complex.norm_conj, norm_one] at hn
    nlinarith [norm_nonneg (z (spectralGenerator U g))]⟩
  map_one' := Subtype.ext (by
    change z (spectralGenerator U 1) = 1
    rw [map_one, map_one])
  map_mul' a b := Subtype.ext (by
    change z (spectralGenerator U (a * b)) = z (spectralGenerator U a) * z (spectralGenerator U b)
    rw [map_mul, map_mul])

/-- The continuous function on the spectrum for a single group element. -/
def spectralCoefficient (g : G) : C(RepresentationSpectrum U, ℂ) :=
  gelfandStarTransform (spectralAlgebra U) (spectralGenerator U g)

theorem spectralCoefficient_apply (g : G) (z : RepresentationSpectrum U) :
    spectralCoefficient U g z = (spectralPointCharacter U z g : ℂ) := rfl

theorem spectralCalculus_spectralCoefficient (g : G) :
    spectralCalculus U (spectralCoefficient U g) = linearRepresentation U g := by
  let Γ := gelfandStarTransform (spectralAlgebra U)
  change ((Γ.symm (Γ (spectralGenerator U g)) : spectralAlgebra U) : H →L[ℂ] H) = _
  rw [Γ.symm_apply_apply]
  rfl

/-- A finitely supported coefficient vector evaluated as a trigonometric polynomial. -/
def trigonometricPolynomial (a : G →₀ ℂ) (χ : G →* Circle) : ℂ :=
  a.sum (fun g c => c * (χ g : ℂ))

/-- The same polynomial evaluated at the represented operators. -/
def trigonometricOperator (a : G →₀ ℂ) : H →L[ℂ] H :=
  a.sum (fun g c => c • linearRepresentation U g)

/-- The polynomial made into a continuous function on the representation spectrum. -/
def spectralPolynomial (a : G →₀ ℂ) : C(RepresentationSpectrum U, ℂ) :=
  a.sum (fun g c => c • spectralCoefficient U g)

theorem spectralPolynomial_apply (a : G →₀ ℂ) (z : RepresentationSpectrum U) :
    spectralPolynomial U a z = trigonometricPolynomial a (spectralPointCharacter U z) := by
  simp only [spectralPolynomial, trigonometricPolynomial, Finsupp.sum, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, spectralCoefficient_apply]

theorem spectralCalculus_spectralPolynomial (a : G →₀ ℂ) :
    spectralCalculus U (spectralPolynomial U a) = trigonometricOperator U a := by
  simp only [spectralPolynomial, trigonometricOperator, Finsupp.sum, map_sum, map_smul,
    spectralCalculus_spectralCoefficient]

theorem spectralCalculus_norm (f : C(RepresentationSpectrum U, ℂ)) :
    ‖spectralCalculus U f‖ = ‖f‖ := by
  let Γ := gelfandStarTransform (spectralAlgebra U)
  have h : Isometry Γ := gelfandTransform_isometry (spectralAlgebra U)
  have hn := h.norm_map_of_map_zero (map_zero Γ) (Γ.symm f)
  rw [Γ.apply_symm_apply] at hn
  exact hn.symm

theorem spectralPointCharacter_injective : Function.Injective (spectralPointCharacter U) := by
  intro z w he
  let Γ := gelfandStarTransform (spectralAlgebra U)
  let φ : spectralAlgebra U →⋆ₐ[ℂ] ℂ := (ContinuousMap.evalStarAlgHom ℂ ℂ z).comp Γ.toStarAlgHom
  let ψ : spectralAlgebra U →⋆ₐ[ℂ] ℂ := (ContinuousMap.evalStarAlgHom ℂ ℂ w).comp Γ.toStarAlgHom
  have hφ : Continuous φ := map_continuous z
  have hψ : Continuous ψ := map_continuous w
  have h : φ = ψ := by
    apply StarAlgHom.ext_topologicalClosure hφ hψ
    apply StarAlgHom.ext_adjoin
    rintro ⟨a, ha⟩ ⟨g, rfl⟩
    change (spectralPointCharacter U z g : ℂ) = (spectralPointCharacter U w g : ℂ)
    rw [he]
  exact DFunLike.ext z w (fun a => congrArg (fun F : spectralAlgebra U →⋆ₐ[ℂ] ℂ => F a) h)

end

end Mixing
end

/-! ## Mixing.CyclicMeasure -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Spectral measures of vectors -/

section

open Filter MeasureTheory Set
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable section

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

instance : MeasurableSpace (RepresentationSpectrum U) := borel _
instance : BorelSpace (RepresentationSpectrum U) := ⟨rfl⟩

variable {X : Type*} [TopologicalSpace X]

/-- A real continuous test function regarded as a complex-valued test function. -/
def complexify (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun z => Complex.ofReal (f z), Complex.continuous_ofReal.comp f.continuous⟩

@[simp] theorem complexify_apply (f : C(X, ℝ)) (z : X) :
    complexify f z = Complex.ofReal (f z) := rfl

theorem complexify_add (f g : C(X, ℝ)) : complexify (f + g) = complexify f + complexify g := by
  ext z
  simp [complexify_apply]

theorem complexify_real_smul (a : ℝ) (f : C(X, ℝ)) :
    complexify (a • f) = (a : ℂ) • complexify f := by
  ext z
  simp [complexify_apply, smul_eq_mul]

theorem complexify_star (f : C(X, ℝ)) : star (complexify f) = complexify f := by
  ext z
  simp [ContinuousMap.star_apply, complexify_apply]

theorem complexify_one : complexify (1 : C(X, ℝ)) = 1 := by
  ext z
  simp

theorem complexify_sqrt_mul_self {f : C(X, ℝ)} (hf : ∀ z, 0 ≤ f z) :
    let g : C(X, ℝ) := ⟨fun z => Real.sqrt (f z), Real.continuous_sqrt.comp f.continuous⟩
    complexify g * complexify g = complexify f := by
  intro g
  ext z
  simp only [ContinuousMap.mul_apply, complexify_apply, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (Real.mul_self_sqrt (hf z))

/-- Evaluation of the calculus on a vector is a positive functional on
real-valued test functions. -/
def vectorStateLinear (x : H) : C(RepresentationSpectrum U, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (⟪x, spectralCalculus U (complexify f) x⟫_ℂ).re
  map_add' f g := by
    rw [complexify_add, map_add]
    simp only [add_apply, inner_add_right, Complex.add_re]
  map_smul' a f := by
    rw [complexify_real_smul, map_smul]
    simp only [smul_apply, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul]

theorem vectorStateLinear_nonneg (x : H) (f : C(RepresentationSpectrum U, ℝ))
    (hf : 0 ≤ f) : 0 ≤ vectorStateLinear U x f := by
  let g : C(RepresentationSpectrum U, ℝ) :=
    ⟨fun z => Real.sqrt (f z), Real.continuous_sqrt.comp f.continuous⟩
  let A := spectralCalculus U (complexify g)
  have hStar : A.adjoint = A := by
    change star (spectralCalculus U (complexify g)) = spectralCalculus U (complexify g)
    rw [← map_star, complexify_star]
  have hg : complexify g * complexify g = complexify f :=
    complexify_sqrt_mul_self (fun z => hf z)
  change 0 ≤ (⟪x, spectralCalculus U (complexify f) x⟫_ℂ).re
  rw [← hg, map_mul]
  change 0 ≤ (⟪x, A (A x)⟫_ℂ).re
  have h := A.adjoint_inner_right x (A x)
  rw [hStar] at h
  rw [h]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (A x)).ge.trans' (sq_nonneg _)

theorem vectorStateLinear_mono (x : H) : Monotone (vectorStateLinear U x) := by
  intro f g hfg
  have hSub : 0 ≤ g - f := fun z => sub_nonneg.mpr (hfg z)
  have h := vectorStateLinear_nonneg U x (g - f) hSub
  rwa [map_sub, sub_nonneg] at h

/-- The real-valued positive functional used in the Riesz–Markov construction. -/
def vectorState (x : H) : C_c(RepresentationSpectrum U, ℝ) →ₚ[ℝ] ℝ where
  toLinearMap :=
    (vectorStateLinear U x).comp
      ({ toFun := fun f => f.toContinuousMap
         map_add' := by intros; rfl
         map_smul' := by intros; rfl } :
        C_c(RepresentationSpectrum U, ℝ) →ₗ[ℝ] C(RepresentationSpectrum U, ℝ))
  monotone' _ _ hfg := vectorStateLinear_mono U x hfg

/-- The finite positive spectral measure of a vector on the representation spectrum. -/
def vectorSpectralMeasure (x : H) : Measure (RepresentationSpectrum U) :=
  RealRMK.rieszMeasure (vectorState U x)

instance vectorSpectralMeasure_isFinite (x : H) : IsFiniteMeasure (vectorSpectralMeasure U x) := by
  constructor
  let f : C_c(RepresentationSpectrum U, ℝ) :=
    { toFun := 1
      hasCompactSupport' := HasCompactSupport.of_compactSpace 1 }
  apply (RealRMK.rieszMeasure_le_of_eq_one (Λ := vectorState U x)
    (f := f) (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)).trans_lt
  exact ENNReal.ofReal_lt_top

theorem integral_vectorSpectralMeasure_real (x : H) (f : C(RepresentationSpectrum U, ℝ)) :
    ∫ z, f z ∂vectorSpectralMeasure U x = (⟪x, spectralCalculus U (complexify f) x⟫_ℂ).re := by
  let fc : C_c(RepresentationSpectrum U, ℝ) :=
    { toContinuousMap := f
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  have h := RealRMK.integral_rieszMeasure (vectorState U x) fc
  change (∫ z, f z ∂vectorSpectralMeasure U x) = _ at h
  exact h

theorem inner_spectralCalculus_complexify_im (x : H) (f : C(RepresentationSpectrum U, ℝ)) :
    (⟪x, spectralCalculus U (complexify f) x⟫_ℂ).im = 0 := by
  let A := spectralCalculus U (complexify f)
  have hStar : A.adjoint = A := by
    change star (spectralCalculus U (complexify f)) = spectralCalculus U (complexify f)
    rw [← map_star, complexify_star]
  have he : conj ⟪x, A x⟫_ℂ = ⟪x, A x⟫_ℂ := by
    rw [inner_conj_symm, ← A.adjoint_inner_right, hStar]
  have h := congrArg Complex.im he
  rw [Complex.conj_im] at h
  exact neg_eq_self.mp h

theorem integral_vectorSpectralMeasure_complexify (x : H) (f : C(RepresentationSpectrum U, ℝ)) :
    ∫ z, complexify f z ∂vectorSpectralMeasure U x =
      ⟪x, spectralCalculus U (complexify f) x⟫_ℂ := by
  have h := integral_ofReal (𝕜 := ℂ) (f := ⇑f) (μ := vectorSpectralMeasure U x)
  rw [integral_vectorSpectralMeasure_real U x f] at h
  change (∫ z, Complex.ofReal (f z) ∂vectorSpectralMeasure U x) = _
  refine h.trans ?_
  exact Complex.ext (by simp) (by
    change 0 = (⟪x, spectralCalculus U (complexify f) x⟫_ℂ).im
    exact (inner_spectralCalculus_complexify_im U x f).symm)

set_option maxHeartbeats 1200000 in
/-- Riesz representation of the complex vector state. -/
theorem integral_vectorSpectralMeasure (x : H) (f : C(RepresentationSpectrum U, ℂ)) :
    ∫ z, f z ∂vectorSpectralMeasure U x = ⟪x, spectralCalculus U f x⟫_ℂ := by
  let re : C(RepresentationSpectrum U, ℝ) := ⟨fun z => (f z).re, Complex.continuous_re.comp f.continuous⟩
  let im : C(RepresentationSpectrum U, ℝ) := ⟨fun z => (f z).im, Complex.continuous_im.comp f.continuous⟩
  have hf : f = complexify re + Complex.I • complexify im := by
    ext z
    change f z = Complex.ofReal (f z).re + Complex.I * Complex.ofReal (f z).im
    exact (Complex.re_add_im (f z)).symm.trans (by rw [mul_comm Complex.I])
  rw [hf, map_add, map_smul, add_apply, smul_apply, inner_add_right, inner_smul_right]
  have hRe := (complexify re).continuous.integrable_of_hasCompactSupport
    (μ := vectorSpectralMeasure U x) (HasCompactSupport.of_compactSpace _)
  have hIm := (complexify im).continuous.integrable_of_hasCompactSupport
    (μ := vectorSpectralMeasure U x) (HasCompactSupport.of_compactSpace _)
  refine (integral_add hRe (hIm.smul Complex.I)).trans ?_
  exact congrArg₂ (· + ·) (integral_vectorSpectralMeasure_complexify U x re)
    ((integral_smul (μ := vectorSpectralMeasure U x) Complex.I (⇑(complexify im))).trans
      (congrArg (Complex.I • ·) (integral_vectorSpectralMeasure_complexify U x im)))

theorem vectorSpectralMeasure_mass (x : H) :
    (vectorSpectralMeasure U x Set.univ).toReal = ‖x‖ ^ 2 := by
  have h := integral_vectorSpectralMeasure_real U x (1 : C(RepresentationSpectrum U, ℝ))
  have hRe : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  change (vectorSpectralMeasure U x).real Set.univ = _
  simpa only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, complexify_one,
    map_one, one_apply_eq_self, hRe] using h

/-- The matrix coefficient of a trigonometric polynomial is integrated against
the vector's spectral measure. -/
theorem integral_spectralPolynomial (x : H) (a : G →₀ ℂ) :
    ∫ z, trigonometricPolynomial a (spectralPointCharacter U z) ∂vectorSpectralMeasure U x =
      ⟪x, trigonometricOperator U a x⟫_ℂ := by
  simpa only [spectralPolynomial_apply, spectralCalculus_spectralPolynomial] using
    integral_vectorSpectralMeasure U x (spectralPolynomial U a)

end

end Mixing
end

/-! ## Mixing.CyclicL2 -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/







/-! # Realizing the cyclic spectral measure in the original Hilbert space -/

section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable section

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

instance vectorSpectralMeasure_regular (x : H) : (vectorSpectralMeasure U x).Regular :=
  RealRMK.regular_rieszMeasure _

/-- Apply a continuous spectral multiplier to the chosen vector. -/
def spectralVectorLinear (x : H) : C(RepresentationSpectrum U, ℂ) →ₗ[ℂ] H where
  toFun f := spectralCalculus U f x
  map_add' f g := by rw [map_add, add_apply]
  map_smul' a f := by rw [map_smul, smul_apply, RingHom.id_apply]

set_option maxHeartbeats 1200000 in
theorem spectralVectorLinear_inner (x : H) (f g : C(RepresentationSpectrum U, ℂ)) :
    ⟪spectralVectorLinear U x f, spectralVectorLinear U x g⟫_ℂ =
      ∫ z, g z * conj (f z) ∂vectorSpectralMeasure U x := by
  change ⟪spectralCalculus U f x, spectralCalculus U g x⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪x, (star (spectralCalculus U f) * spectralCalculus U g) x⟫_ℂ = _
  rw [← map_star, ← map_mul, ← integral_vectorSpectralMeasure]
  apply integral_congr_ae
  exact .of_forall fun z => by
    change conj (f z) * g z = g z * conj (f z)
    exact mul_comm _ _

theorem spectralVectorLinear_norm (x : H) (f : C(RepresentationSpectrum U, ℂ)) :
    ‖spectralVectorLinear U x f‖ = ‖ContinuousMap.toLp 2 (vectorSpectralMeasure U x) ℂ f‖ := by
  have h := (spectralVectorLinear_inner U x f f).trans
    (ContinuousMap.inner_toLp (vectorSpectralMeasure U x) f f).symm
  have hNorm := congrArg Complex.re h
  simp only [show ∀ y : H, (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ),
    show ∀ y : Lp ℂ 2 (vectorSpectralMeasure U x), (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2
      from inner_self_eq_norm_sq (𝕜 := ℂ)] at hNorm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hNorm

/-- The vector's cyclic spectral isometry, extending continuous multipliers to
all of the spectral `L²` space. -/
def cyclicSpectralIsometry (x : H) : Lp ℂ 2 (vectorSpectralMeasure U x) →ₗᵢ[ℂ] H :=
  (spectralVectorLinear U x).extendOfIsometry
    (ContinuousMap.toLp_denseRange (p := 2) ℂ (vectorSpectralMeasure U x) ℂ ENNReal.ofNat_ne_top)
    (spectralVectorLinear_norm U x)

theorem cyclicSpectralIsometry_toLp (x : H) (f : C(RepresentationSpectrum U, ℂ)) :
    cyclicSpectralIsometry U x (ContinuousMap.toLp 2 (vectorSpectralMeasure U x) ℂ f) =
      spectralCalculus U f x :=
  LinearMap.extendOfIsometry_eq _ _ _ f

theorem inner_cyclicSpectralIsometry_spectralCalculus (x : H)
    (w : Lp ℂ 2 (vectorSpectralMeasure U x)) (f : C(RepresentationSpectrum U, ℂ)) :
    ⟪cyclicSpectralIsometry U x w, spectralCalculus U f x⟫_ℂ =
      ⟪w, ContinuousMap.toLp 2 (vectorSpectralMeasure U x) ℂ f⟫_ℂ := by
  rw [← cyclicSpectralIsometry_toLp]
  exact (cyclicSpectralIsometry U x).inner_map_map _ _

theorem inner_cyclicSpectralIsometry_indicator (x : H)
    {A : Set (RepresentationSpectrum U)} (hA : MeasurableSet A)
    (f : C(RepresentationSpectrum U, ℂ)) :
    ⟪cyclicSpectralIsometry U x (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ)),
      spectralCalculus U f x⟫_ℂ =
      ∫ z in A, f z ∂vectorSpectralMeasure U x := by
  rw [inner_cyclicSpectralIsometry_spectralCalculus, L2.inner_indicatorConstLp_one]
  exact integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    (vectorSpectralMeasure U x) f).filter_mono ae_restrict_le)

/-- A vector in an ultrafilter operator's kernel has no spectral atoms.
The test vector for a point mass is the image of its indicator under the
cyclic spectral isometry. Its matrix coefficient has constant nonzero
modulus if the point mass is positive. -/
theorem vectorSpectralMeasure_noAtoms_of_ultrafilterOperator_apply_eq_zero
    (x : H) (p : Ultrafilter G) (hx : ultrafilterOperator U p x = 0) :
    NullSingletonClass (vectorSpectralMeasure U x) := by
  constructor
  intro z
  let μ := vectorSpectralMeasure U x
  let A := ({z} : Set (RepresentationSpectrum U))
  have hA : MeasurableSet A := measurableSet_singleton _
  let w := cyclicSpectralIsometry U x (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ))
  have hcoeff (g : G) : ⟪w, U g x⟫_ℂ = (μ.real A : ℂ) * spectralCoefficient U g z := by
    change ⟪w, linearRepresentation U g x⟫_ℂ = _
    rw [← spectralCalculus_spectralCoefficient U g]
    change ⟪cyclicSpectralIsometry U x (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ)),
      spectralCalculus U (spectralCoefficient U g) x⟫_ℂ = _
    rw [inner_cyclicSpectralIsometry_indicator U x hA]
    change (∫ t in {z}, spectralCoefficient U g t ∂μ) = _
    rw [integral_singleton]
    rfl
  have hNorm (g : G) : ‖⟪w, U g x⟫_ℂ‖ = μ.real A := by
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
      spectralCoefficient_apply, Circle.norm_coe, mul_one]
  have hlim := (tendsto_ultrafilterOperator_coeff U p w x).norm
  have hzero : μ.real A = 0 := by
    rw [hx, inner_zero_right, norm_zero] at hlim
    have he : Tendsto (fun g : G => ‖⟪w, U g x⟫_ℂ‖) (p : Filter G) (𝓝 (μ.real A)) :=
      tendsto_const_nhds.congr' (.of_forall fun g => (hNorm g).symm)
    exact tendsto_nhds_unique he hlim
  exact (measureReal_eq_zero_iff (measure_ne_top μ A)).mp hzero

end

end Mixing
end

/-! ## Mixing.SpectralDual -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # Spectral measures on the Pontryagin dual -/

section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Mixing Topology

namespace Mixing

variable {G : Type*} [Group G]

noncomputable section

/-- The Pontryagin dual endowed with its compact-open topology for discrete G. -/
abbrev DiscreteDual (G : Type*) [Group G] := @PontryaginDual G _ ⊥

instance : MeasurableSpace (DiscreteDual G) := borel _
instance : BorelSpace (DiscreteDual G) := ⟨rfl⟩

instance discreteDual_compactSpace : CompactSpace (DiscreteDual G) := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  change CompactSpace (G →ₜ* Circle)
  infer_instance

/-- Evaluation of a character at a fixed group element, as a circle-valued continuous map. -/
def dualEvaluation (g : G) : C(DiscreteDual G, Circle) := by
  let _ : TopologicalSpace G := ⊥
  exact (⟨fun χ : G →ₜ* Circle => χ g, continuous_eval_const g⟩ : C(G →ₜ* Circle, Circle))

variable {H : Type*} [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- A spectrum point gives a continuous character of discrete G. -/
def spectralPointDual (z : RepresentationSpectrum U) : DiscreteDual G := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  exact ⟨spectralPointCharacter U z, continuous_of_discreteTopology⟩

theorem spectralPointDual_continuous : Continuous (spectralPointDual U) := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  change Continuous (fun z : RepresentationSpectrum U => (spectralPointDual U z : G →ₜ* Circle))
  apply ContinuousMonoidHom.continuous_of_continuous_uncurry
  rw [continuous_iff_continuousAt]
  rintro ⟨z, g⟩
  have hg : ∀ᶠ t : RepresentationSpectrum U × G in 𝓝 (z, g), t.2 = g := by
    have h : ∀ᶠ g' in 𝓝 g, g' = g := (isOpen_discrete _).mem_nhds (Set.mem_singleton g)
    exact (continuous_snd.tendsto (z, g)).eventually h
  have hc : Continuous (fun z' : RepresentationSpectrum U => dualEvaluation g (spectralPointDual U z')) := by
    exact (spectralCoefficient U g).continuous.subtype_mk _
  have ht := (hc.comp continuous_fst).tendsto (z, g)
  apply ht.congr'
  filter_upwards [hg] with t ht
  change spectralPointCharacter U t.1 g = spectralPointCharacter U t.1 t.2
  rw [ht]

theorem spectralPointDual_injective : Function.Injective (spectralPointDual U) := by
  intro z w h
  apply spectralPointCharacter_injective U
  ext g
  exact congrArg (fun χ => (dualEvaluation g χ : ℂ)) h

/-- The spectral measure of the vector on the paper's common frequency space. -/
def dualVectorSpectralMeasure (x : H) : Measure (DiscreteDual G) :=
  (vectorSpectralMeasure U x).map (spectralPointDual U)

instance dualVectorSpectralMeasure_isFinite (x : H) : IsFiniteMeasure (dualVectorSpectralMeasure U x) :=
  Measure.isFiniteMeasure_map _ _

instance dualVectorSpectralMeasure_regular (x : H) : (dualVectorSpectralMeasure U x).Regular := by
  have : (dualVectorSpectralMeasure U x).InnerRegular :=
    Measure.InnerRegular.map_of_continuous (spectralPointDual_continuous U)
  infer_instance

/-- The Fourier coefficient at a group element, with the convention linear
in the acted-on vector. -/
def spectralFourier (μ : Measure (DiscreteDual G)) (g : G) : ℂ :=
  ∫ χ, (dualEvaluation g χ : ℂ) ∂μ

theorem spectralFourier_dualVectorSpectralMeasure (x : H) (g : G) :
    spectralFourier (dualVectorSpectralMeasure U x) g = ⟪x, U g x⟫_ℂ := by
  unfold spectralFourier dualVectorSpectralMeasure
  rw [integral_map (spectralPointDual_continuous U).measurable.aemeasurable]
  · calc
      _ = ∫ z, spectralCoefficient U g z ∂vectorSpectralMeasure U x :=
        integral_congr_ae (.of_forall fun _ => rfl)
      _ = _ := by
        rw [integral_vectorSpectralMeasure, spectralCalculus_spectralCoefficient]
        rfl
  · exact (continuous_subtype_val.comp (dualEvaluation g).continuous).aestronglyMeasurable

/-- The spectral Fourier formulation of ultrafilter mixing before passing to
a maximal spectral type. The tested family is `βG+P`. -/
theorem isUMixing_iff_all_vector_fourier_vanish (P : Set (Ultrafilter G)) :
    IsUMixing U P ↔ ∀ x : H, ∀ p ∈ P, ∀ q : Ultrafilter G,
      Tendsto (spectralFourier (dualVectorSpectralMeasure U x))
        ((q * p : Ultrafilter G) : Filter G) (𝓝 0) := by
  constructor
  · intro hU x p hp q
    have hzero : ultrafilterOperator U (q * p) = 0 := by
      rw [ultrafilterOperator_mul, hU p hp, mul_zero]
    rw [funext (spectralFourier_dualVectorSpectralMeasure U x)]
    simpa only [hzero, zero_apply, inner_zero_right] using
      tendsto_ultrafilterOperator_coeff U (q * p) x x
  · intro hU p hp
    apply ContinuousLinearMap.coe_injective
    rw [ContinuousLinearMap.toLinearMap_zero, ← inner_map_self_eq_zero]
    intro x
    have hlim := tendsto_ultrafilterOperator_coeff U (pure 1 * p) x x
    have heq : (pure 1 : Ultrafilter G) * p = p := by
      apply Ultrafilter.coe_inj.mp
      ext S
      change (∀ᶠ a in ((pure 1 * p : Ultrafilter G) : Filter G), a ∈ S) ↔
        ∀ᶠ a in (p : Filter G), a ∈ S
      simp [Ultrafilter.eventually_mul]
    have hlim' := hU x p hp (pure 1)
    rw [heq] at hlim
    rw [heq, funext (spectralFourier_dualVectorSpectralMeasure U x)] at hlim'
    have hzero := tendsto_nhds_unique hlim hlim'
    rw [ContinuousLinearMap.coe_coe, ← inner_conj_symm, hzero, map_zero]

end

end Mixing
end

/-! ## Mixing.FourierUniqueness -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/








/-! # Fourier uniqueness on the compact dual -/

section

open Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal Pointwise Topology

namespace Mixing

variable {G : Type*} [Group G]

noncomputable section

/-- The dual evaluation functions are a multiplicative family of complex continuous functions. -/
def dualCharacters : G →* C(DiscreteDual G, ℂ) where
  toFun g := ⟨fun χ => (dualEvaluation g χ : ℂ), continuous_subtype_val.comp (dualEvaluation g).continuous⟩
  map_one' := by
    let _ : TopologicalSpace G := ⊥
    ext χ
    change ((χ 1 : Circle) : ℂ) = 1
    rw [map_one, Circle.coe_one]
  map_mul' a b := by
    let _ : TopologicalSpace G := ⊥
    ext χ
    change ((χ (a * b) : Circle) : ℂ) = ((χ a : Circle) : ℂ) * ((χ b : Circle) : ℂ)
    rw [map_mul, Circle.coe_mul]

theorem dualCharacters_star (g : G) : star (dualCharacters g) = dualCharacters g⁻¹ := by
  let _ : TopologicalSpace G := ⊥
  ext χ
  change star ((χ g : Circle) : ℂ) = ((χ g⁻¹ : Circle) : ℂ)
  rw [map_inv, Circle.coe_inv_eq_conj, Complex.star_def]

/-- Trigonometric polynomials are dense in the continuous functions on the
compact dual. -/
theorem denseRange_dualCharacterSpan :
    Dense (((Submodule.span ℂ (Set.range (dualCharacters (G := G)))) : Submodule ℂ
      C(DiscreteDual G, ℂ)) : Set C(DiscreteDual G, ℂ)) := by
  let S : StarSubalgebra ℂ C(DiscreteDual G, ℂ) :=
    StarAlgebra.adjoin ℂ (Set.range (dualCharacters (G := G)))
  have hspan : S.toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range (dualCharacters (G := G))) := by
    unfold S
    rw [StarAlgebra.adjoin_eq_span]
    have hStar : star (Set.range (dualCharacters (G := G))) ⊆
        Set.range (dualCharacters (G := G)) := by
      intro f hf
      obtain ⟨g, hg⟩ := Set.mem_star.mp hf
      exact ⟨g⁻¹, by rw [← dualCharacters_star, hg, star_star]⟩
    rw [union_eq_left.mpr hStar]
    let M : Submonoid C(DiscreteDual G, ℂ) := MonoidHom.mrange (dualCharacters (G := G))
    change Submodule.span ℂ
      (↑(Submonoid.closure (M : Set C(DiscreteDual G, ℂ))) : Set C(DiscreteDual G, ℂ)) = _
    rw [Submonoid.closure_eq]
    rfl
  have hSep : S.SeparatesPoints := by
    let _ : TopologicalSpace G := ⊥
    intro χ ψ hne
    have h : ∃ g : G, dualEvaluation g χ ≠ dualEvaluation g ψ := by
      by_contra! hh
      exact hne (PontryaginDual.ext hh)
    obtain ⟨g, hg⟩ := h
    have hMem : dualCharacters g ∈ S := StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self g)
    refine ⟨dualCharacters g, ⟨dualCharacters g, hMem, rfl⟩, ?_⟩
    exact fun h => hg (Subtype.ext h)
  have hDense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hSep
  rw [← hspan, dense_iff_closure_eq]
  exact congrArg (fun A : StarSubalgebra ℂ C(DiscreteDual G, ℂ) => (A : Set C(DiscreteDual G, ℂ))) hDense

/-- Integration against a finite measure as a bounded functional on continuous tests. -/
def integralContinuousDual (μ : Measure (DiscreteDual G)) [IsFiniteMeasure μ] :
    C(DiscreteDual G, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

theorem integralContinuousDual_apply (μ : Measure (DiscreteDual G)) [IsFiniteMeasure μ]
    (f : C(DiscreteDual G, ℂ)) :
    integralContinuousDual μ f = ∫ χ, f χ ∂μ := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ f) = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ f)

/-- Finite regular measures on the dual are determined by their Fourier coefficients. -/
theorem eq_of_spectralFourier_eq (μ ν : Measure (DiscreteDual G))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.Regular] [ν.Regular]
    (h : ∀ g : G, spectralFourier μ g = spectralFourier ν g) : μ = ν := by
  let I := integralContinuousDual μ - integralContinuousDual ν
  have hLin : ∀ f : C(DiscreteDual G, ℂ), integralContinuousDual μ f = integralContinuousDual ν f := by
    intro f
    have hSub : Submodule.span ℂ (Set.range (dualCharacters (G := G))) ≤ I.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      change integralContinuousDual μ (dualCharacters g) - integralContinuousDual ν (dualCharacters g) = 0
      rw [sub_eq_zero, integralContinuousDual_apply, integralContinuousDual_apply]
      exact h g
    have hs : ((Submodule.span ℂ (Set.range (dualCharacters (G := G))) : Submodule ℂ
      C(DiscreteDual G, ℂ)) : Set C(DiscreteDual G, ℂ)) ⊆ (I.ker : Set C(DiscreteDual G, ℂ)) := hSub
    have hClosure := closure_minimal hs I.isClosed_ker
    have hMem : f ∈ I.ker :=
      hClosure ((denseRange_dualCharacterSpan (G := G)) f)
    exact sub_eq_zero.mp hMem
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have h' := hLin (complexify f.toContinuousMap)
  rw [integralContinuousDual_apply, integralContinuousDual_apply] at h'
  change (∫ χ, (f χ : ℂ) ∂μ) = (∫ χ, (f χ : ℂ) ∂ν) at h'
  have hμ := integral_ofReal (𝕜 := ℂ) (μ := μ) (f := ⇑f)
  have hν := integral_ofReal (𝕜 := ℂ) (μ := ν) (f := ⇑f)
  exact Complex.ofReal_injective (hμ.symm.trans (h'.trans hν))

instance discreteDual_metrizableSpace [Countable G] : MetrizableSpace (DiscreteDual G) := by
  let e (χ : DiscreteDual G) (g : G) := dualEvaluation g χ
  have hc : Continuous e := continuous_pi fun g => (dualEvaluation g).continuous
  have hi : Function.Injective e := by
    let _ : TopologicalSpace G := ⊥
    intro χ ψ h
    exact PontryaginDual.ext (congr_fun h)
  exact (hc.isClosedEmbedding hi).isEmbedding.metrizableSpace

/-- Convolution multiplies Fourier coefficients on the compact dual. -/
theorem spectralFourier_mconv [Countable G] (μ ν : Measure (DiscreteDual G))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : G) :
    spectralFourier (μ ∗ₘ ν) g = spectralFourier μ g * spectralFourier ν g := by
  let _ : TopologicalSpace G := ⊥
  have h_eval : Measurable (fun χ : DiscreteDual G => (dualEvaluation g χ : ℂ)) :=
    (continuous_subtype_val.comp (dualEvaluation g).continuous).measurable
  unfold spectralFourier Measure.mconv
  rw [integral_map (continuous_mul.measurable.aemeasurable) h_eval.aestronglyMeasurable]
  change (∫ z : DiscreteDual G × DiscreteDual G, (dualEvaluation g (z.1 * z.2) : ℂ) ∂μ.prod ν) = _
  calc
    _ = ∫ z : DiscreteDual G × DiscreteDual G,
      (dualEvaluation g z.1 : ℂ) * (dualEvaluation g z.2 : ℂ) ∂μ.prod ν := by
      apply integral_congr_ae
      exact .of_forall fun z => by
        change ((z.1 g * z.2 g : Circle) : ℂ) = ((z.1 g : Circle) : ℂ) * ((z.2 g : Circle) : ℂ)
        exact Circle.coe_mul _ _
    _ = _ := integral_prod_mul (μ := μ) (ν := ν)
      (fun χ => (dualEvaluation g χ : ℂ)) (fun χ => (dualEvaluation g χ : ℂ))

/-- Equality (18)'s spectral consequence. If the diagonal matrix coefficient
of a vector is the product of two other diagonal coefficients, its spectral
measure is the convolution of the two spectral measures. -/
theorem dualVectorSpectralMeasure_eq_mconv_of_coefficients [Countable G] [IsMulCommutative G]
    {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] [NormedAddCommGroup H₃]
    [InnerProductSpace ℂ H₁] [InnerProductSpace ℂ H₂] [InnerProductSpace ℂ H₃]
    [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    (U₁ : G →* (H₁ ≃ₗᵢ[ℂ] H₁)) (U₂ : G →* (H₂ ≃ₗᵢ[ℂ] H₂)) (U₃ : G →* (H₃ ≃ₗᵢ[ℂ] H₃))
    (x₁ : H₁) (x₂ : H₂) (x₃ : H₃)
    (h : ∀ g : G, inner ℂ x₃ (U₃ g x₃) = inner ℂ x₁ (U₁ g x₁) * inner ℂ x₂ (U₂ g x₂)) :
    dualVectorSpectralMeasure U₃ x₃ = dualVectorSpectralMeasure U₁ x₁ ∗ₘ dualVectorSpectralMeasure U₂ x₂ := by
  let μ := dualVectorSpectralMeasure U₁ x₁
  let ν := dualVectorSpectralMeasure U₂ x₂
  have : IsFiniteMeasure (μ ∗ₘ ν) := Measure.isFiniteMeasure_map _ _
  apply eq_of_spectralFourier_eq
  intro g
  rw [spectralFourier_mconv, spectralFourier_dualVectorSpectralMeasure,
    spectralFourier_dualVectorSpectralMeasure, spectralFourier_dualVectorSpectralMeasure]
  exact h g

/-- An isometric intertwiner preserves vector spectral measures. -/
theorem dualVectorSpectralMeasure_eq_of_isometric_intertwiner [IsMulCommutative G]
    {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ H] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : G →* (K ≃ₗᵢ[ℂ] K))
    (J : H →ₗᵢ[ℂ] K) (hJ : ∀ g x, J (U g x) = V g (J x)) (x : H) :
    dualVectorSpectralMeasure V (J x) = dualVectorSpectralMeasure U x := by
  apply eq_of_spectralFourier_eq
  intro g
  rw [spectralFourier_dualVectorSpectralMeasure, spectralFourier_dualVectorSpectralMeasure, ← hJ]
  exact J.inner_map_map _ _

end

end Mixing
end

/-! ## Mixing.MildMixing -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Rigid vectors and mild mixing -/

section

open Filter Set
open scoped InnerProductSpace Mixing Topology

namespace Mixing

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- The free idempotents `E(G*)`. -/
def freeIdempotentUltrafilters (G : Type*) [Group G] : Set (Ultrafilter G) :=
  {p | p ∈ freeUltrafilters G ∧ p * p = p}

omit [Group G] in
theorem isClosed_freeUltrafilters : IsClosed (freeUltrafilters G) := by
  have h : freeUltrafilters G = ⋂ S : {S : Set G // S ∈ (cofinite : Filter G)}, {p | S.val ∈ p} := by
    ext p
    simp only [freeUltrafilters, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    rfl
  rw [h]
  exact isClosed_iInter fun S => ultrafilter_isClosed_basic S.val

theorem mul_mem_freeUltrafilters {p q : Ultrafilter G} (hq : q ∈ freeUltrafilters G) :
    p * q ∈ freeUltrafilters G := by
  intro S hS
  change ∀ᶠ a in ((p * q : Ultrafilter G) : Filter G), a ∈ S
  rw [Ultrafilter.eventually_mul]
  filter_upwards with a
  exact hq (((mul_right_injective a).tendsto_cofinite) hS)

/-- Weak convergence of the orbit of `x` to `x` along the displayed sequence. -/
def IsRigidAlong (g : ℕ → G) (x : H) : Prop :=
  ∀ y : H, Tendsto (fun n => ⟪y, U (g n) x⟫_ℂ) atTop (𝓝 ⟪y, x⟫_ℂ)

/-- A vector is rigid if its orbit returns weakly along a sequence escaping finite sets. -/
def IsRigidVector (x : H) : Prop :=
  ∃ g : ℕ → G, Tendsto g atTop cofinite ∧ IsRigidAlong U g x

/-- Mild mixing means that zero is the only rigid vector. -/
def IsMildlyMixing : Prop := ∀ x : H, IsRigidVector U x → x = 0

/-- Lemma 6. A rigid sequence yields a free idempotent ultrafilter fixing the vector. -/
theorem exists_freeIdempotent_fixed_of_rigidAlong (g : ℕ → G) (hg : Tendsto g atTop cofinite)
    (x : H) (hx : IsRigidAlong U g x) :
    ∃ p ∈ freeIdempotentUltrafilters G, ultrafilterOperator U p x = x := by
  let S : Set (Ultrafilter G) := {p | p ∈ freeUltrafilters G ∧ ultrafilterOperator U p x = x}
  have hNonempty : S.Nonempty := by
    obtain ⟨p, hp⟩ := exists_ultrafilter_le (Filter.map g atTop)
    refine ⟨p, hp.trans hg, ?_⟩
    apply ext_inner_left ℂ
    intro y
    have hlim : Tendsto (fun a : G => ⟪y, U a x⟫_ℂ) (Filter.map g atTop) (𝓝 ⟪y, x⟫_ℂ) :=
      Filter.tendsto_map'_iff.mpr (hx y)
    exact tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff U p y x)
      (hlim.mono_left hp)
  have hClosed : IsClosed S := by
    have hFix : IsClosed (⋂ y : H, {p | ⟪y, ultrafilterOperator U p x⟫_ℂ = ⟪y, x⟫_ℂ}) := by
      apply isClosed_iInter
      intro y
      exact isClosed_eq
        ((ContinuousLinearMapWOT.continuous_dual_apply x (InnerProductSpace.toDual ℂ H y)).comp
          (continuous_ultrafilterOperator_wot U)) continuous_const
    have he : S = freeUltrafilters G ∩ ⋂ y : H,
        {p | ⟪y, ultrafilterOperator U p x⟫_ℂ = ⟪y, x⟫_ℂ} := by
      ext p
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact and_congr_right fun _ => ⟨fun h y => congrArg (inner ℂ y) h, ext_inner_left ℂ⟩
    rw [he]
    exact isClosed_freeUltrafilters.inter hFix
  have hMul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S := by
    rintro p ⟨_, hp⟩ q ⟨hq₁, hq₂⟩
    refine ⟨mul_mem_freeUltrafilters hq₁, ?_⟩
    rw [ultrafilterOperator_mul]
    change ultrafilterOperator U p (ultrafilterOperator U q x) = x
    rw [hq₂, hp]
  obtain ⟨p, ⟨hp, hfix⟩, hidem⟩ := exists_idempotent_in_compact_subsemigroup
    Ultrafilter.continuous_mul_left S hNonempty hClosed.isCompact hMul
  exact ⟨p, ⟨hp, hidem⟩, hfix⟩

/-- Lemma 7. A free idempotent acts as a self-adjoint idempotent. -/
theorem ultrafilterOperator_isOrthogonalProjection (p : Ultrafilter G)
    (hp : p ∈ freeIdempotentUltrafilters G) :
    ultrafilterOperator U p * ultrafilterOperator U p = ultrafilterOperator U p ∧
      IsSelfAdjoint (ultrafilterOperator U p) := by
  have hIdem : ultrafilterOperator U p * ultrafilterOperator U p = ultrafilterOperator U p := by
    rw [← ultrafilterOperator_mul, hp.2]
  exact ⟨hIdem, isSelfAdjoint_of_idempotent_contraction _ hIdem
    (ultrafilterOperator_norm_le_one U p)⟩

/-- If the weak ultrafilter limit of a vector equals the vector itself, then
the unitary orbit also converges to that vector in norm along the ultrafilter. -/
theorem tendsto_orbit_of_ultrafilter_fixed (p : Ultrafilter G) (x : H)
    (hx : ultrafilterOperator U p x = x) :
    Tendsto (fun g => U g x) (p : Filter G) (𝓝 x) := by
  have hCoeff := tendsto_ultrafilterOperator_coeff U p x x
  rw [hx] at hCoeff
  have hRe := (Complex.continuous_re.tendsto _).comp hCoeff
  have hSq : Tendsto (fun g => ‖U g x - x‖ ^ 2) (p : Filter G) (𝓝 (0 : ℝ)) := by
    have hRe' : Tendsto (fun g => (⟪x, U g x⟫_ℂ).re) (p : Filter G) (𝓝 (‖x‖ ^ 2)) := by
      have heq : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
      simpa only [Function.comp_def, heq] using hRe
    have hlim := (tendsto_const_nhds (x := ‖x‖ ^ 2 + ‖x‖ ^ 2)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hRe')
    have hEq (g : G) : ‖U g x - x‖ ^ 2 = ‖x‖ ^ 2 + ‖x‖ ^ 2 - 2 * (⟪x, U g x⟫_ℂ).re := by
      rw [norm_sub_sq (𝕜 := ℂ), (U g).norm_map, ← inner_conj_symm (U g x) x]
      change ‖x‖ ^ 2 - 2 * (star (⟪x, U g x⟫_ℂ)).re + ‖x‖ ^ 2 = _
      rw [Complex.star_def, Complex.conj_re]
      ring
    have hz : ‖x‖ ^ 2 + ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 = 0 := by ring
    simpa only [hEq, hz] using hlim
  rw [Metric.tendsto_nhds] at hSq ⊢
  intro ε hε
  filter_upwards [hSq (ε ^ 2) (sq_pos_of_pos hε)] with g hg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hg
  rw [dist_eq_norm]
  by_contra! h
  exact hg.not_ge (pow_le_pow_left₀ hε.le h 2)

/-- A vector fixed by a free ultrafilter is rigid along an escaping sequence. -/
theorem isRigidVector_of_ultrafilter_fixed [Countable G] (p : Ultrafilter G)
    (hp : p ∈ freeUltrafilters G) (x : H) (hx : ultrafilterOperator U p x = x) :
    IsRigidVector U x := by
  obtain ⟨e, he⟩ := exists_injective_nat G
  let _ : (cofinite : Filter G).IsCountablyGenerated := by
    rw [← he.comap_cofinite_eq, Nat.cofinite_eq_atTop]
    infer_instance
  let f := fun g : G => U g x
  let l : Filter G := cofinite ⊓ comap f (𝓝 x)
  have hpl : (p : Filter G) ≤ l :=
    le_inf hp (tendsto_orbit_of_ultrafilter_fixed U p x hx).le_comap
  let _ : NeBot l := neBot_of_le hpl
  obtain ⟨g, hg⟩ := Filter.exists_seq_tendsto l
  refine ⟨g, hg.mono_right inf_le_left, ?_⟩
  intro y
  have hnorm : Tendsto (f ∘ g) atTop (𝓝 x) := tendsto_comap.comp (hg.mono_right inf_le_right)
  exact ((InnerProductSpace.toDual ℂ H y).continuous.tendsto x).comp hnorm

/-- Proposition 5. Mild mixing is precisely mixing along all free idempotent
ultrafilters. -/
theorem isMildlyMixing_iff_isUMixing_freeIdempotents [Countable G] :
    IsMildlyMixing U ↔ IsUMixing U (freeIdempotentUltrafilters G) := by
  constructor
  · intro h p hp
    apply ContinuousLinearMap.ext
    intro x
    apply h
    have hIdem := (ultrafilterOperator_isOrthogonalProjection U p hp).1
    exact isRigidVector_of_ultrafilter_fixed U p hp.1 _
      (congrArg (fun T : H →L[ℂ] H => T x) hIdem)
  · rintro h x ⟨g, hg, hx⟩
    obtain ⟨p, hp, hfix⟩ := exists_freeIdempotent_fixed_of_rigidAlong U g hg x hx
    rw [h p hp, zero_apply] at hfix
    exact hfix.symm

end Mixing
end

/-! ## Mixing.SpectralMeasureClass -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/








/-! # Hilbert-space spectral criteria in the measure class -/

section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Mixing Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- Vanishing of the weak ultrafilter coefficient persists after multiplying
the spectral Fourier integrand by an arbitrary integrable scalar weight. -/
theorem tendsto_weighted_spectralCoefficient_zero (x : H) (p : Ultrafilter G)
    (hx : ultrafilterOperator U p x = 0)
    (w : RepresentationSpectrum U → ℂ) (hw : Measurable w)
    (hInt : Integrable w (vectorSpectralMeasure U x)) :
    Tendsto (fun g => ∫ z, w z * spectralCoefficient U g z ∂vectorSpectralMeasure U x)
      (p : Filter G) (𝓝 0) := by
  let μ := vectorSpectralMeasure U x
  let A (n : ℕ) : Set (RepresentationSpectrum U) := {z | ‖w z‖ ≤ n}
  let wN (n : ℕ) := (A n).indicator w
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le hw.norm measurable_const
  have hm (n : ℕ) : Measurable (wN n) := hw.indicator (hA n)
  have hBound (n : ℕ) (z : RepresentationSpectrum U) : ‖wN n z‖ ≤ n := by
    by_cases hz : z ∈ A n
    · change ‖(A n).indicator w z‖ ≤ n
      rw [Set.indicator_of_mem hz]
      exact hz
    · simp [wN, Set.indicator_of_notMem hz]
  have hiN (n : ℕ) : Integrable (wN n) μ :=
    Integrable.of_bound (hm n).aestronglyMeasurable n (.of_forall (hBound n))
  have hIntMul (g : G) (f : RepresentationSpectrum U → ℂ) (hf : Measurable f)
      (hi : Integrable f μ) : Integrable (fun z => f z * spectralCoefficient U g z) μ := by
    apply hi.norm.mono' (hf.mul (spectralCoefficient U g).continuous.measurable).aestronglyMeasurable
    exact .of_forall fun z => by
      rw [Pi.mul_apply, norm_mul, spectralCoefficient_apply, Circle.norm_coe, mul_one]
  have hCutLim (n : ℕ) : Tendsto (fun g => ∫ z, wN n z * spectralCoefficient U g z ∂μ)
      (p : Filter G) (𝓝 0) := by
    have hLp : MemLp (fun z => conj (wN n z)) 2 μ :=
      MemLp.of_bound (Complex.continuous_conj.measurable.comp (hm n)).aestronglyMeasurable n
        (.of_forall fun z => by simpa only [Complex.norm_conj] using hBound n z)
    let y := cyclicSpectralIsometry U x (hLp.toLp _)
    have hCoeff (g : G) : (∫ z, wN n z * spectralCoefficient U g z ∂μ) = ⟪y, U g x⟫_ℂ := by
      change _ = ⟪y, linearRepresentation U g x⟫_ℂ
      rw [← spectralCalculus_spectralCoefficient U g]
      change _ = ⟪cyclicSpectralIsometry U x (hLp.toLp _), spectralCalculus U (spectralCoefficient U g) x⟫_ℂ
      rw [inner_cyclicSpectralIsometry_spectralCalculus, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hLp.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
        (spectralCoefficient U g)] with z hz hz'
      rw [hz, hz', RCLike.inner_apply', starRingEnd_self_apply]
    have ht := tendsto_ultrafilterOperator_coeff U p y x
    rw [hx, inner_zero_right] at ht
    simpa only [hCoeff] using ht
  have hTail (n : ℕ) (z : RepresentationSpectrum U) : ‖w z - wN n z‖ ≤ ‖w z‖ := by
    by_cases hz : z ∈ A n
    · simp [wN, Set.indicator_of_mem hz]
    · simp [wN, Set.indicator_of_notMem hz]
  have hTailLim (z : RepresentationSpectrum U) : Tendsto (fun n => ‖w z - wN n z‖) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖w z‖
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hz : z ∈ A n := hN.trans (by exact_mod_cast hn)
    simp [wN, Set.indicator_of_mem hz]
  have hL1 : Tendsto (fun n => ∫ z, ‖w z - wN n z‖ ∂μ) atTop (𝓝 0) := by
    simpa only [Pi.sub_apply, integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := μ) (fun z => ‖w z‖)
        (fun n => ((hw.sub (hm n)).norm).aestronglyMeasurable) hInt.norm
        (fun n => .of_forall fun z => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hTail n z) (.of_forall hTailLim)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (hL1.eventually_lt_const (half_pos hε)).exists
  filter_upwards [(hCutLim n).norm.eventually_lt_const (show ‖(0 : ℂ)‖ < ε / 2 by simpa using half_pos hε)]
    with g hg
  rw [dist_zero_right]
  have hErr : ‖(∫ z, w z * spectralCoefficient U g z ∂μ) -
      ∫ z, wN n z * spectralCoefficient U g z ∂μ‖ ≤ ∫ z, ‖w z - wN n z‖ ∂μ := by
    rw [← integral_sub' (hIntMul g w hw hInt) (hIntMul g (wN n) (hm n) (hiN n))]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    exact .of_forall fun z => by
      simp only [Pi.sub_apply]
      rw [← sub_mul, norm_mul, spectralCoefficient_apply, Circle.norm_coe, mul_one]
  let a := ∫ z, w z * spectralCoefficient U g z ∂μ
  let b := ∫ z, wN n z * spectralCoefficient U g z ∂μ
  have hTri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (a - b) b
  have hTri' : ‖a‖ ≤ (∫ z, ‖w z - wN n z‖ ∂μ) + ‖b‖ :=
    hTri.trans (add_le_add hErr le_rfl)
  exact hTri'.trans_lt (by linarith [add_lt_add hn hg])

/-- Every finite positive measure absolutely continuous with respect to the
spectral measure of a vector in the ultrafilter kernel has a vanishing
Fourier transform along that ultrafilter. -/
theorem tendsto_spectralFourier_zero_of_ac (x : H) (p : Ultrafilter G)
    (hx : ultrafilterOperator U p x = 0) (ν : Measure (DiscreteDual G)) [IsFiniteMeasure ν]
    (hν : ν ≪ dualVectorSpectralMeasure U x) :
    Tendsto (spectralFourier ν) (p : Filter G) (𝓝 0) := by
  let σ := dualVectorSpectralMeasure U x
  let w (χ : DiscreteDual G) : ℂ := ((ν.rnDeriv σ χ).toReal : ℂ)
  have hw : Measurable w :=
    Complex.continuous_ofReal.measurable.comp ((Measure.measurable_rnDeriv _ _).ennreal_toReal)
  have hwi : Integrable w σ :=
    (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := σ)).ofReal
  let f := spectralPointDual U
  have hf : Measurable f := (spectralPointDual_continuous U).measurable
  have hlim := tendsto_weighted_spectralCoefficient_zero U x p hx (w ∘ f) (hw.comp hf)
    (hwi.comp_measurable hf)
  refine hlim.congr' (.of_forall fun g => ?_)
  change (∫ z, w (f z) * spectralCoefficient U g z ∂vectorSpectralMeasure U x) =
    ∫ χ, (dualEvaluation g χ : ℂ) ∂ν
  have hIntegrand (z : RepresentationSpectrum U) :
      w (f z) * spectralCoefficient U g z = w (f z) * (dualEvaluation g (f z) : ℂ) := rfl
  simp_rw [hIntegrand]
  have hMeas : Measurable fun χ => w χ * (dualEvaluation g χ : ℂ) :=
    hw.mul (continuous_subtype_val.comp (dualEvaluation g).continuous).measurable
  calc
    _ = ∫ χ, w χ * (dualEvaluation g χ : ℂ) ∂σ :=
      (integral_map hf.aemeasurable hMeas.aestronglyMeasurable).symm
    _ = _ := integral_rnDeriv_smul hν

/-- A vector whose spectral measure dominates all vector spectral measures
represents the maximal spectral type. -/
def IsMaximalSpectralVector (x : H) : Prop :=
  ∀ y : H, dualVectorSpectralMeasure U y ≪ dualVectorSpectralMeasure U x

/-- The measure-class form of Theorem 6.1(ii) for finite positive measures.
The right side allows every measure dominated by the maximal spectral type,
which is stronger than testing only equivalent measures. -/
theorem theorem6_1_ii_positiveMeasureClass (P : Set (Ultrafilter G))
    (x : H) (hx : IsMaximalSpectralVector U x) :
    IsUMixing U P ↔
      ∀ (ν : Measure (DiscreteDual G)) [IsFiniteMeasure ν], ν ≪ dualVectorSpectralMeasure U x →
        ∀ p ∈ P, ∀ q : Ultrafilter G,
          Tendsto (spectralFourier ν) ((q * p : Ultrafilter G) : Filter G) (𝓝 0) := by
  constructor
  · intro h ν _ hν p hp q
    apply tendsto_spectralFourier_zero_of_ac U x (q * p) _ ν hν
    rw [ultrafilterOperator_mul, h p hp, mul_zero, zero_apply]
  · intro h
    apply (isUMixing_iff_all_vector_fourier_vanish U P).mpr
    intro y p hp q
    exact @h (dualVectorSpectralMeasure U y) _ (hx y) p hp q

/-- Theorem 6.1(ii) phrased using exactly the mutually absolutely continuous
finite positive representatives of the maximal spectral type. -/
theorem theorem6_1_ii_equivalent_positiveMeasureClass (P : Set (Ultrafilter G))
    (x : H) (hx : IsMaximalSpectralVector U x) :
    IsUMixing U P ↔
      ∀ (ν : Measure (DiscreteDual G)) [IsFiniteMeasure ν],
        ν ≪ dualVectorSpectralMeasure U x → dualVectorSpectralMeasure U x ≪ ν →
        ∀ p ∈ P, ∀ q : Ultrafilter G,
          Tendsto (spectralFourier ν) ((q * p : Ultrafilter G) : Filter G) (𝓝 0) := by
  constructor
  · intro h ν _ hν _
    have hm := (theorem6_1_ii_positiveMeasureClass U P x hx).mp h
    exact @hm ν _ hν
  · intro h
    apply (isUMixing_iff_all_vector_fourier_vanish U P).mpr
    intro y p hp q
    have hZero : ultrafilterOperator U p x = 0 := by
      let r := inverseUltrafilter p * p
      have hRefl := Measure.AbsolutelyContinuous.refl (dualVectorSpectralMeasure U x)
      have hFourier := @h (dualVectorSpectralMeasure U x) _ hRefl hRefl p hp (inverseUltrafilter p)
      rw [funext (spectralFourier_dualVectorSpectralMeasure U x)] at hFourier
      have he := tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff U r x x) hFourier
      rw [show r = inverseUltrafilter p * p from rfl, ultrafilterOperator_mul,
        ultrafilterOperator_inverse] at he
      change ⟪x, (ultrafilterOperator U p).adjoint (ultrafilterOperator U p x)⟫_ℂ = 0 at he
      rw [ContinuousLinearMap.adjoint_inner_right] at he
      exact inner_self_eq_zero.mp he
    have hZero' : ultrafilterOperator U (q * p) x = 0 := by
      rw [ultrafilterOperator_mul]
      change ultrafilterOperator U q (ultrafilterOperator U p x) = _
      rw [hZero, map_zero]
    exact tendsto_spectralFourier_zero_of_ac U x (q * p) hZero' (dualVectorSpectralMeasure U y) (hx y)

/-- Theorem 6.1(iii). Every finite positive representative of the maximal
spectral type is Rajchman exactly when the representation is strongly mixing. -/
theorem theorem6_1_iii_equivalent_positiveMeasureClass
    (x : H) (hx : IsMaximalSpectralVector U x) :
    IsStronglyMixing U ↔
      ∀ (ν : Measure (DiscreteDual G)) [IsFiniteMeasure ν],
        ν ≪ dualVectorSpectralMeasure U x → dualVectorSpectralMeasure U x ≪ ν →
        Tendsto (spectralFourier ν) cofinite (𝓝 0) := by
  rw [isStronglyMixing_iff_isUMixing_free U, theorem6_1_ii_equivalent_positiveMeasureClass U _ x hx]
  constructor
  · intro h ν _ hν hν'
    apply (Filter.tendsto_iff_ultrafilter _ _ _).mpr
    intro p hp
    have hlim := @h ν _ hν hν' p hp (pure 1)
    have heq : (pure 1 : Ultrafilter G) * p = p := by
      apply Ultrafilter.coe_inj.mp
      ext S
      change (∀ᶠ a in ((pure 1 * p : Ultrafilter G) : Filter G), a ∈ S) ↔
        ∀ᶠ a in (p : Filter G), a ∈ S
      simp [Ultrafilter.eventually_mul]
    rwa [heq] at hlim
  · intro h ν _ hν hν' p hp q
    exact (@h ν _ hν hν').mono_left (mul_mem_freeUltrafilters (p := q) hp)

/-- Theorem 6.1(iv). Set the reference measure to Haar measure to obtain the
absolutely continuous spectral criterion. -/
theorem theorem6_1_iv_equivalent_positiveMeasureClass (reference : Measure (DiscreteDual G))
    (x : H) (hx : IsMaximalSpectralVector U x) :
    (∀ y : H, dualVectorSpectralMeasure U y ≪ reference) ↔
      ∀ (ν : Measure (DiscreteDual G)) [IsFiniteMeasure ν],
        ν ≪ dualVectorSpectralMeasure U x → dualVectorSpectralMeasure U x ≪ ν → ν ≪ reference := by
  constructor
  · intro h ν _ hν _
    exact hν.trans (h x)
  · intro h y
    let σ := dualVectorSpectralMeasure U x
    have hσ := @h σ _ (Measure.AbsolutelyContinuous.refl σ) (Measure.AbsolutelyContinuous.refl σ)
    exact (hx y).trans hσ

end Mixing
end

/-! ## Mixing.SpectralOrthogonality -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Orthogonality from mutually singular spectral measures -/

section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

theorem spectralCalculus_complexify_adjoint (f : C(RepresentationSpectrum U, ℝ)) :
    (spectralCalculus U (complexify f)).adjoint = spectralCalculus U (complexify f) := by
  change star (spectralCalculus U (complexify f)) = _
  rw [← map_star, complexify_star]

theorem norm_spectralCalculus_complexify_sq (x : H) (f : C(RepresentationSpectrum U, ℝ)) :
    ‖spectralCalculus U (complexify f) x‖ ^ 2 =
      ∫ z, (f z) ^ 2 ∂vectorSpectralMeasure U x := by
  have hMul : complexify (f ^ 2) = complexify f * complexify f := by
    ext z
    simp only [complexify_apply, ContinuousMap.mul_apply, pow_two, Complex.ofReal_mul]
  have h := integral_vectorSpectralMeasure_real U x (f ^ 2)
  rw [hMul, map_mul] at h
  change (∫ z, (f z) ^ 2 ∂vectorSpectralMeasure U x) =
    (⟪x, spectralCalculus U (complexify f) (spectralCalculus U (complexify f) x)⟫_ℂ).re at h
  let A := spectralCalculus U (complexify f)
  have hInner := A.adjoint_inner_right x (A x)
  rw [show A.adjoint = A from spectralCalculus_complexify_adjoint U f] at hInner
  have hNorm : (⟪A x, A x⟫_ℂ).re = ‖A x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  exact (h.trans ((congrArg Complex.re hInner).trans hNorm)).symm

theorem norm_spectralCalculus_complexify_lt_of_zero_on (x : H)
    (f : C(RepresentationSpectrum U, ℝ)) {K : Set (RepresentationSpectrum U)}
    (hK : MeasurableSet K) (hf : ∀ z, f z ∈ Icc (0 : ℝ) 1) (hfK : Set.EqOn f 0 K)
    {ε : ℝ} (hε : 0 < ε) (hMass : vectorSpectralMeasure U x Kᶜ < ENNReal.ofReal (ε ^ 2)) :
    ‖spectralCalculus U (complexify f) x‖ < ε := by
  let μ := vectorSpectralMeasure U x
  have hi : Integrable (fun z => (f z) ^ 2) μ :=
    (f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (Kᶜ.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const _).indicator hK.compl
  have hBound : (∫ z, (f z) ^ 2 ∂μ) ≤ μ.real Kᶜ := by
    calc
      _ ≤ ∫ z, Kᶜ.indicator (fun _ => (1 : ℝ)) z ∂μ := by
        apply integral_mono hi hi'
        intro z
        by_cases hz : z ∈ K
        · have h0 : f z = 0 := hfK hz
          simp [h0, hz]
        · rw [Set.indicator_of_mem (show z ∈ Kᶜ from hz)]
          nlinarith [(hf z).1, (hf z).2, mul_nonneg (hf z).1 (sub_nonneg.mpr (hf z).2)]
      _ = _ := by rw [integral_indicator hK.compl, setIntegral_const, smul_eq_mul, mul_one]
  have hlt : μ.real Kᶜ < ε ^ 2 := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top μ Kᶜ) ENNReal.ofReal_ne_top).mpr hMass
    rwa [ENNReal.toReal_ofReal (sq_nonneg ε)] at hh
  have hsq : ‖spectralCalculus U (complexify f) x‖ ^ 2 < ε ^ 2 :=
    (norm_spectralCalculus_complexify_sq U x f).trans_lt (hBound.trans_lt hlt)
  by_contra! h
  exact hsq.not_ge (pow_le_pow_left₀ hε.le h 2)

/-- The spectral orthogonality used in Theorem 6.2. The two vectors live in
the same representation, and singularity is tested on the common dual. -/
theorem inner_eq_zero_of_dualVectorSpectralMeasure_mutuallySingular (x y : H)
    (h : dualVectorSpectralMeasure U x ⟂ₘ dualVectorSpectralMeasure U y) : ⟪x, y⟫_ℂ = 0 := by
  obtain ⟨A, hA, hAx, hAy⟩ := h
  let z := spectralPointDual U
  let B := z ⁻¹' A
  let μ := vectorSpectralMeasure U x
  let ν := vectorSpectralMeasure U y
  have hz : Measurable z := (spectralPointDual_continuous U).measurable
  have hB : MeasurableSet B := hz hA
  have hBx : μ B = 0 := by
    rw [dualVectorSpectralMeasure, Measure.map_apply hz hA] at hAx
    exact hAx
  have hBy : ν Bᶜ = 0 := by
    rw [dualVectorSpectralMeasure, Measure.map_apply hz hA.compl] at hAy
    exact hAy
  by_contra hNonzero
  let ε := ‖⟪x, y⟫_ℂ‖ / (2 * (‖x‖ + ‖y‖ + 1))
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hNonzero) (by positivity)
  let δ := ENNReal.ofReal (ε ^ 2)
  have hδ : δ ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'
  obtain ⟨K, hK, hKc, hμK⟩ := hB.compl.exists_isCompact_sdiff_lt (measure_ne_top μ Bᶜ) hδ
  obtain ⟨L, hL, hLc, hνL⟩ := hB.exists_isCompact_sdiff_lt (measure_ne_top ν B) hδ
  have hμ : μ Kᶜ < δ := by
    have hs : Kᶜ ⊆ (Bᶜ \ K) ∪ B := fun t ht => by
      by_cases hb : t ∈ B
      · exact Or.inr hb
      · exact Or.inl ⟨hb, ht⟩
    exact (measure_mono hs).trans_lt ((measure_union_le _ _).trans_lt (by rwa [hBx, add_zero]))
  have hν : ν Lᶜ < δ := by
    have hs : Lᶜ ⊆ (B \ L) ∪ Bᶜ := fun t ht => by
      by_cases hb : t ∈ B
      · exact Or.inl ⟨hb, ht⟩
      · exact Or.inr hb
    exact (measure_mono hs).trans_lt ((measure_union_le _ _).trans_lt (by rwa [hBy, add_zero]))
  have hSep : _root_.Disjoint L K := Set.disjoint_left.mpr fun t ht hk => hK hk (hL ht)
  obtain ⟨f, hfL, hfK, hf⟩ :=
    exists_continuous_zero_one_of_isClosed hLc.isClosed hKc.isClosed hSep
  let P := spectralCalculus U (complexify f)
  have hX : ‖x - P x‖ < ε := by
    have hf' (z : RepresentationSpectrum U) : (1 - f) z ∈ Icc (0 : ℝ) 1 := by
      change 0 ≤ 1 - f z ∧ 1 - f z ≤ 1
      exact ⟨sub_nonneg.mpr (hf z).2, by linarith [(hf z).1]⟩
    have hfK' : Set.EqOn ((1 : C(RepresentationSpectrum U, ℝ)) - f)
        (0 : C(RepresentationSpectrum U, ℝ)) K := by
      intro z hz
      change 1 - f z = 0
      rw [hfK hz]
      exact sub_self 1
    have hlt := norm_spectralCalculus_complexify_lt_of_zero_on U x (1 - f)
      hKc.isClosed.measurableSet hf' hfK' hε hμ
    have hComp : complexify (1 - f) = 1 - complexify f := by
      ext z
      change Complex.ofReal (1 - f z) = 1 - Complex.ofReal (f z)
      simp
    rw [hComp, map_sub, map_one, sub_apply, one_apply_eq_self] at hlt
    exact hlt
  have hY : ‖P y‖ < ε :=
    norm_spectralCalculus_complexify_lt_of_zero_on U y f hLc.isClosed.measurableSet hf hfL hε hν
  have hInner : ⟪x, y⟫_ℂ = ⟪x - P x, y⟫_ℂ + ⟪x, P y⟫_ℂ := by
    have hAdj : ⟪x, P y⟫_ℂ = ⟪P x, y⟫_ℂ := by
      have hi := P.adjoint_inner_right x y
      rw [show P.adjoint = P from spectralCalculus_complexify_adjoint U f] at hi
      exact hi
    rw [hAdj, inner_sub_left, sub_add_cancel]
  have hEstimate : ‖⟪x, y⟫_ℂ‖ ≤ ε * (‖x‖ + ‖y‖) := by
    calc
      _ ≤ ‖⟪x - P x, y⟫_ℂ‖ + ‖⟪x, P y⟫_ℂ‖ := hInner ▸ norm_add_le _ _
      _ ≤ ‖x - P x‖ * ‖y‖ + ‖x‖ * ‖P y‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ε * (‖x‖ + ‖y‖) := by
        nlinarith [mul_le_mul_of_nonneg_right hX.le (norm_nonneg y),
          mul_le_mul_of_nonneg_left hY.le (norm_nonneg x)]
  have hεEq : ε * (2 * (‖x‖ + ‖y‖ + 1)) = ‖⟪x, y⟫_ℂ‖ :=
    div_mul_cancel₀ _ (by positivity)
  have hProd : 0 ≤ ε * (‖x‖ + ‖y‖) := by positivity
  nlinarith only [hEstimate, hεEq, hε, hProd]

end Mixing
end

/-! ## Mixing.SpectralMeasureSubmodule -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/
/- Adapted for the four-witness certificate: qualify measure evaluation lemmas
   for the pinned mathlib revision. -/






/-! # Absolute continuity of vector spectral measures -/

section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

section RegularOrder

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Order on finite regular measures can be tested by nonnegative continuous functions. -/
theorem measure_le_of_integral_nonnegative (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.Regular] [ν.Regular]
    (h : ∀ f : C(X, ℝ), 0 ≤ f → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) : μ ≤ ν := by
  refine Measure.le_iff.mpr fun A hA => ?_
  by_contra! hNot
  obtain ⟨K, hKA, hK, hKt⟩ := hA.exists_lt_isCompact_of_ne_top (measure_ne_top μ A) hNot
  obtain ⟨O, hKO, hO, hOt⟩ := K.exists_isOpen_lt_of_lt (μ K) ((measure_mono hKA).trans_lt hKt)
  obtain ⟨f, hf1, _, hf2, hf3⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hO hKO
  have hLow (x : X) : K.indicator (fun _ => (1 : ℝ)) x ≤ f x := by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, hf1 hx]
      exact le_rfl
    · rw [Set.indicator_of_notMem hx]
      exact (hf3 x).1
  have hHigh (x : X) : f x ≤ O.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ O
    · rw [Set.indicator_of_mem hx]
      exact (hf3 x).2
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hf2 h))]
  have hiμ : Integrable (⇑f) μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiν : Integrable (⇑f) ν :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hReal : μ.real K ≤ ν.real O := calc
    _ = ∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂μ := (integral_indicator_one hK.measurableSet).symm
    _ ≤ ∫ x, f x ∂μ := integral_mono ((integrable_const _).indicator hK.measurableSet) hiμ hLow
    _ ≤ ∫ x, f x ∂ν := h f (fun x => (hf3 x).1)
    _ ≤ ∫ x, O.indicator (fun _ => (1 : ℝ)) x ∂ν :=
      integral_mono hiν ((integrable_const _).indicator hO.measurableSet) hHigh
    _ = _ := integral_indicator_one hO.measurableSet
  exact hOt.not_ge ((ENNReal.toReal_le_toReal (measure_ne_top μ K) (measure_ne_top ν O)).mp hReal)

end RegularOrder

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- The integral of a nonnegative continuous spectral test is the squared norm of its
square-root multiplier on the vector. -/
theorem integral_vectorSpectralMeasure_eq_sqrt_norm (x : H)
    (f : C(RepresentationSpectrum U, ℝ)) (hf : 0 ≤ f) :
    (∫ z, f z ∂vectorSpectralMeasure U x) =
      ‖spectralCalculus U (complexify
        ⟨fun z => Real.sqrt (f z), Real.continuous_sqrt.comp f.continuous⟩) x‖ ^ 2 := by
  rw [norm_spectralCalculus_complexify_sq]
  apply integral_congr_ae
  exact .of_forall fun z => (Real.sq_sqrt (hf z)).symm

set_option maxHeartbeats 1200000 in
theorem vectorSpectralMeasure_add_le (x y : H) :
    vectorSpectralMeasure U (x + y) ≤ (2 : ℝ≥0∞) • (vectorSpectralMeasure U x + vectorSpectralMeasure U y) := by
  let μ := vectorSpectralMeasure U x + vectorSpectralMeasure U y
  have : IsFiniteMeasure ((2 : ℝ≥0∞) • μ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top μ _)
  apply measure_le_of_integral_nonnegative
  intro f hf
  rw [integral_smul_measure, integral_add_measure]
  · rw [integral_vectorSpectralMeasure_eq_sqrt_norm U (x + y) f hf,
      integral_vectorSpectralMeasure_eq_sqrt_norm U x f hf,
      integral_vectorSpectralMeasure_eq_sqrt_norm U y f hf]
    simp only [map_add, ENNReal.toReal_ofNat, smul_eq_mul]
    let A := spectralCalculus U (complexify ⟨fun z => Real.sqrt (f z), Real.continuous_sqrt.comp f.continuous⟩)
    change ‖A x + A y‖ ^ 2 ≤ 2 * (‖A x‖ ^ 2 + ‖A y‖ ^ 2)
    have hTri := norm_add_le (A x) (A y)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hTri 2
    nlinarith only [hsq, sq_nonneg (‖A x‖ - ‖A y‖)]
  all_goals exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem dualVectorSpectralMeasure_add_le (x y : H) :
    dualVectorSpectralMeasure U (x + y) ≤
      (2 : ℝ≥0∞) • (dualVectorSpectralMeasure U x + dualVectorSpectralMeasure U y) := by
  have hf := (spectralPointDual_continuous U).measurable
  have hm := Measure.map_mono (vectorSpectralMeasure_add_le U x y) hf
  rw [Measure.map_smul (2 : ℝ≥0∞) hf.aemeasurable, Measure.map_add _ _ hf] at hm
  exact hm

theorem dualVectorSpectralMeasure_univ (x : H) :
    dualVectorSpectralMeasure U x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  unfold dualVectorSpectralMeasure
  rw [Measure.map_apply (spectralPointDual_continuous U).measurable MeasurableSet.univ, preimage_univ]
  conv_rhs => rw [← vectorSpectralMeasure_mass U x, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem dualVectorSpectralMeasure_map_unitary (g : G) (x : H) :
    dualVectorSpectralMeasure U (U g x) = dualVectorSpectralMeasure U x := by
  apply eq_of_spectralFourier_eq
  intro a
  rw [spectralFourier_dualVectorSpectralMeasure, spectralFourier_dualVectorSpectralMeasure]
  have hComm : U a (U g x) = U g (U a x) := by
    change (U a * U g) x = (U g * U a) x
    rw [← map_mul, ← map_mul, mul_comm' a g]
  rw [hComm, (U g).inner_map_map]

theorem dualVectorSpectralMeasure_smul (c : ℂ) (x : H) :
    dualVectorSpectralMeasure U (c • x) = ENNReal.ofReal (‖c‖ ^ 2) • dualVectorSpectralMeasure U x := by
  let μ := dualVectorSpectralMeasure U x
  have : IsFiniteMeasure (ENNReal.ofReal (‖c‖ ^ 2) • μ) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  apply eq_of_spectralFourier_eq
  intro g
  rw [spectralFourier_dualVectorSpectralMeasure, (U g).map_smul, inner_smul_left, inner_smul_right]
  unfold spectralFourier
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _)]
  change star c * (c * ⟪x, U g x⟫_ℂ) =
    Complex.ofReal (‖c‖ ^ 2) * ∫ χ, (dualEvaluation g χ : ℂ) ∂μ
  rw [← mul_assoc, Complex.star_def, mul_comm (conj c) c, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact congrArg (Complex.ofReal (‖c‖ ^ 2) * ·) (spectralFourier_dualVectorSpectralMeasure U x g).symm

/-- The vectors whose spectral measure is absolutely continuous with respect
to a given measure form an invariant linear subspace. -/
noncomputable def spectralAbsoluteContinuousSubmodule (μ : Measure (DiscreteDual G)) : Submodule ℂ H where
  carrier := {x | dualVectorSpectralMeasure U x ≪ μ}
  zero_mem' := fun A _ => measure_mono_null (Set.subset_univ A) (by simp [dualVectorSpectralMeasure_univ])
  add_mem' := fun {x y} hx hy A hA => by
    apply le_antisymm ((dualVectorSpectralMeasure_add_le U x y) A |>.trans_eq ?_) bot_le
    simp only [Measure.smul_apply, Measure.add_apply, hx hA, hy hA, add_zero, smul_zero, bot_eq_zero]
  smul_mem' := fun c {x} hx A hA => by
    simp only [dualVectorSpectralMeasure_smul, Measure.smul_apply, hx hA, smul_zero]

theorem spectralAbsoluteContinuousSubmodule_invariant
    (μ : Measure (DiscreteDual G)) (g : G) (x : H)
    (hx : x ∈ spectralAbsoluteContinuousSubmodule U μ) :
    U g x ∈ spectralAbsoluteContinuousSubmodule U μ := by
  change dualVectorSpectralMeasure U (U g x) ≪ μ
  rw [dualVectorSpectralMeasure_map_unitary]
  exact hx

theorem spectralAbsoluteContinuousSubmodule_isClosed (μ : Measure (DiscreteDual G)) :
    IsClosed (spectralAbsoluteContinuousSubmodule U μ : Set H) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  intro A hA
  have hbound (n : ℕ) : dualVectorSpectralMeasure U x A ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (‖x - u n‖ ^ 2) := by
    have h := (dualVectorSpectralMeasure_add_le U (u n) (x - u n)) A
    rw [show u n + (x - u n) = x by abel, Measure.smul_apply, Measure.add_apply,
      (hu n : dualVectorSpectralMeasure U (u n) ≪ μ) hA, zero_add, smul_eq_mul] at h
    refine h.trans ?_
    gcongr
    exact (measure_mono (Set.subset_univ A)).trans_eq (dualVectorSpectralMeasure_univ U (x - u n))
  have h := (tendsto_const_nhds (x := x)).sub hlim
  rw [sub_self] at h
  have hh : Tendsto (fun n => (2 : ℝ≥0∞) * ENNReal.ofReal (‖x - u n‖ ^ 2)) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuous_ofReal.tendsto _).comp (h.norm.pow 2)
    rw [norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero] at h0
    simpa only [Function.comp_def, mul_zero] using
      ENNReal.Tendsto.const_mul (a := 2) h0 (Or.inr ENNReal.ofNat_ne_top)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hh hbound) bot_le

end Mixing
end

/-! ## Mixing.MaximalSpectralVector -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/
/- Adapted for the four-witness certificate: qualify measure evaluation lemmas
   for the pinned mathlib revision. -/





/-! # A maximal spectral vector for a separable representation -/

section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable section

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

def IsInvariantSubmodule (K : Submodule ℂ H) : Prop :=
  ∀ g : G, ∀ x ∈ K, U g x ∈ K

omit [IsMulCommutative G] [CompleteSpace H] in
theorem IsInvariantSubmodule.sup {U : G →* (H ≃ₗᵢ[ℂ] H)} {K L : Submodule ℂ H}
    (hK : IsInvariantSubmodule U K) (hL : IsInvariantSubmodule U L) :
    IsInvariantSubmodule U (K ⊔ L) := by
  intro g x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨U g a, hK g a ha, U g b, hL g b hb, rfl⟩

omit [IsMulCommutative G] [CompleteSpace H] in
theorem IsInvariantSubmodule.closure {U : G →* (H ≃ₗᵢ[ℂ] H)} {K : Submodule ℂ H}
    (hK : IsInvariantSubmodule U K) : IsInvariantSubmodule U K.topologicalClosure := by
  intro g x hx
  have hImage : U g '' (K : Set H) ⊆ K := by
    rintro _ ⟨a, ha, rfl⟩
    exact hK g a ha
  exact closure_mono hImage (image_closure_subset_closure_image (U g).continuous ⟨x, hx, rfl⟩)

omit [IsMulCommutative G] [CompleteSpace H] in
theorem IsInvariantSubmodule.orthogonal {U : G →* (H ≃ₗᵢ[ℂ] H)} {K : Submodule ℂ H}
    (hK : IsInvariantSubmodule U K) : IsInvariantSubmodule U Kᗮ := by
  intro g x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have hg : U g (U g⁻¹ y) = y := by
    change (U g * U g⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  calc
    ⟪y, U g x⟫_ℂ = ⟪U g (U g⁻¹ y), U g x⟫_ℂ := by rw [hg]
    _ = ⟪U g⁻¹ y, x⟫_ℂ := (U g).inner_map_map _ _
    _ = 0 := hx _ (hK g⁻¹ y hy)

/-- The closed subspace generated by one orbit. -/
def cyclicClosedSubmodule (x : H) : ClosedSubmodule ℂ H :=
  (Submodule.span ℂ (Set.range fun g : G => U g x)).closure

omit [IsMulCommutative G] [CompleteSpace H] in
theorem mem_cyclicClosedSubmodule (x : H) : x ∈ cyclicClosedSubmodule U x := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨1, ?_⟩
  change U 1 x = x
  rw [map_one]
  rfl

omit [IsMulCommutative G] [CompleteSpace H] in
theorem cyclicClosedSubmodule_le (x : H) (K : ClosedSubmodule ℂ H) (hK : IsInvariantSubmodule U K)
    (hx : x ∈ K) : cyclicClosedSubmodule U x ≤ K := by
  change (Submodule.span ℂ (Set.range fun g : G => U g x)).closure ≤ K
  rw [Submodule.closure_le, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact hK g x hx

omit [IsMulCommutative G] [CompleteSpace H] in
theorem cyclicClosedSubmodule_invariant (x : H) : IsInvariantSubmodule U (cyclicClosedSubmodule U x) := by
  apply IsInvariantSubmodule.closure
  intro g y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    apply Submodule.subset_span
    refine ⟨g * a, ?_⟩
    change U (g * a) x = U g (U a x)
    rw [map_mul]
    rfl
  | zero => simp
  | add y z _ _ hy hz => exact map_add (U g) y z ▸ Submodule.add_mem _ hy hz
  | smul c y _ hy => exact map_smul (U g) c y ▸ Submodule.smul_mem _ c hy

omit [IsMulCommutative G] [CompleteSpace H] in
theorem isInvariantSubmodule_closedSup (K L : ClosedSubmodule ℂ H)
    (hK : IsInvariantSubmodule U K) (hL : IsInvariantSubmodule U L) :
    IsInvariantSubmodule U (K ⊔ L : ClosedSubmodule ℂ H).toSubmodule := by
  rw [ClosedSubmodule.toSubmodule_sup]
  exact (hK.sup hL).closure

/-- Orthogonal projection onto an invariant closed subspace can only decrease a
vector spectral measure. -/
theorem dualVectorSpectralMeasure_starProjection_le (K : ClosedSubmodule ℂ H)
    (hK : IsInvariantSubmodule U K) (x : H) :
    dualVectorSpectralMeasure U (K.toSubmodule.starProjection x) ≤ dualVectorSpectralMeasure U x := by
  let y := K.toSubmodule.starProjection x
  let z := x - y
  have hy : y ∈ K := Submodule.starProjection_apply_mem _ _
  have hz : z ∈ K.toSubmoduleᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have he : x = y + z := by dsimp [z]; abel
  have hμ : dualVectorSpectralMeasure U x =
      dualVectorSpectralMeasure U y + dualVectorSpectralMeasure U z := by
    apply eq_of_spectralFourier_eq
    intro g
    have hiY : Integrable (fun χ => (dualEvaluation g χ : ℂ)) (dualVectorSpectralMeasure U y) :=
      (continuous_subtype_val.comp (dualEvaluation g).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hiZ : Integrable (fun χ => (dualEvaluation g χ : ℂ)) (dualVectorSpectralMeasure U z) :=
      (continuous_subtype_val.comp (dualEvaluation g).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hAdd : spectralFourier (dualVectorSpectralMeasure U y + dualVectorSpectralMeasure U z) g =
        spectralFourier (dualVectorSpectralMeasure U y) g + spectralFourier (dualVectorSpectralMeasure U z) g :=
      integral_add_measure hiY hiZ
    rw [hAdd, spectralFourier_dualVectorSpectralMeasure, spectralFourier_dualVectorSpectralMeasure,
      spectralFourier_dualVectorSpectralMeasure]
    have hOrth₁ : ⟪y, U g z⟫_ℂ = 0 := by
      have hh := hK.orthogonal g z hz
      rw [Submodule.mem_orthogonal] at hh
      exact hh y hy
    have hOrth₂ : ⟪z, U g y⟫_ℂ = 0 := by
      have hh := hz
      rw [Submodule.mem_orthogonal] at hh
      rw [← inner_conj_symm, hh _ (hK g y hy), map_zero]
    rw [he, map_add, inner_add_left, inner_add_right, inner_add_right, hOrth₁, hOrth₂, add_zero, zero_add]
  change dualVectorSpectralMeasure U y ≤ _
  rw [hμ]
  exact le_add_of_nonneg_right bot_le

/-- Start at zero and adjoin the cyclic orbit of each orthogonal residual in turn. -/
def partialCyclicSubmodule (v : ℕ → H) : ℕ → ClosedSubmodule ℂ H
  | 0 => ⊥
  | n + 1 =>
    let W := partialCyclicSubmodule v n
    W ⊔ cyclicClosedSubmodule U (v n - W.toSubmodule.starProjection (v n))

def orthogonalCyclicResidual (v : ℕ → H) (n : ℕ) : H :=
  v n - (partialCyclicSubmodule U v n).toSubmodule.starProjection (v n)

omit [IsMulCommutative G] in
theorem partialCyclicSubmodule_succ (v : ℕ → H) (n : ℕ) :
    partialCyclicSubmodule U v (n + 1) =
      partialCyclicSubmodule U v n ⊔ cyclicClosedSubmodule U (orthogonalCyclicResidual U v n) := rfl

omit [IsMulCommutative G] in
theorem partialCyclicSubmodule_monotone (v : ℕ → H) :
    Monotone (partialCyclicSubmodule U v) :=
  monotone_nat_of_le_succ fun n => partialCyclicSubmodule_succ U v n ▸ le_sup_left

omit [IsMulCommutative G] in
theorem partialCyclicSubmodule_invariant (v : ℕ → H) (n : ℕ) :
    IsInvariantSubmodule U (partialCyclicSubmodule U v n) := by
  induction n with
  | zero =>
    intro g x hx
    have hx' : x = 0 := hx
    simp [hx']
  | succ n ih =>
    rw [partialCyclicSubmodule_succ]
    exact isInvariantSubmodule_closedSup U _ _ ih (cyclicClosedSubmodule_invariant U _)

omit [IsMulCommutative G] in
theorem orthogonalCyclicResidual_mem_orthogonal (v : ℕ → H) (n : ℕ) :
    orthogonalCyclicResidual U v n ∈ (partialCyclicSubmodule U v n).toSubmoduleᗮ :=
  Submodule.sub_starProjection_mem_orthogonal _

omit [IsMulCommutative G] in
theorem cyclicClosedSubmodule_residual_le_orthogonal (v : ℕ → H) (n : ℕ) :
    (cyclicClosedSubmodule U (orthogonalCyclicResidual U v n)).toSubmodule ≤
      (partialCyclicSubmodule U v n).toSubmoduleᗮ := by
  let W : ClosedSubmodule ℂ H := ⟨(partialCyclicSubmodule U v n).toSubmoduleᗮ,
    Submodule.isClosed_orthogonal _⟩
  exact cyclicClosedSubmodule_le U _ W (partialCyclicSubmodule_invariant U v n).orthogonal
    (orthogonalCyclicResidual_mem_orthogonal U v n)

omit [IsMulCommutative G] in
theorem orthogonalCyclicResidual_orthogonal_to_other (v : ℕ → H) {n m : ℕ} (h : n ≠ m) :
    orthogonalCyclicResidual U v m ∈
      (cyclicClosedSubmodule U (orthogonalCyclicResidual U v n)).toSubmoduleᗮ := by
  have hBefore (i j : ℕ) (hij : i < j) :
      cyclicClosedSubmodule U (orthogonalCyclicResidual U v i) ≤ partialCyclicSubmodule U v j :=
    (show cyclicClosedSubmodule U (orthogonalCyclicResidual U v i) ≤ partialCyclicSubmodule U v (i + 1) by
      rw [partialCyclicSubmodule_succ]
      exact le_sup_right).trans (partialCyclicSubmodule_monotone U v (Nat.succ_le_of_lt hij))
  rcases lt_or_gt_of_ne h with hnm | hmn
  · exact Submodule.orthogonal_le (hBefore n m hnm) (orthogonalCyclicResidual_mem_orthogonal U v m)
  · rw [Submodule.mem_orthogonal]
    intro x hx
    have hx' := cyclicClosedSubmodule_residual_le_orthogonal U v n hx
    have hy := hBefore m n hmn (mem_cyclicClosedSubmodule U (orthogonalCyclicResidual U v m))
    rw [Submodule.mem_orthogonal] at hx'
    rw [← inner_conj_symm, hx' _ hy, map_zero]

/-- A geometrically weighted sum of the normalized orthogonal residuals has
each residual as a nonzero scalar multiple of one of its invariant projections. -/
theorem exists_vector_dominating_residual_measures (v : ℕ → H) :
    ∃ x : H, ∀ n, dualVectorSpectralMeasure U (orthogonalCyclicResidual U v n) ≪
      dualVectorSpectralMeasure U x := by
  let r := orthogonalCyclicResidual U v
  let c (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / (‖r n‖ + 1)
  have hc (n : ℕ) : 0 < c n := by
    positivity
  let f (n : ℕ) : H := (c n : ℂ) • r n
  have hSumm : Summable f := by
    apply Summable.of_norm_bounded (g := fun n => (1 / 2 : ℝ) ^ n) (summable_geometric_of_lt_one
      (by norm_num) (by norm_num))
    intro n
    change ‖(c n : ℂ) • r n‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc n).le]
    change ((1 / 2 : ℝ) ^ n / (‖r n‖ + 1)) * ‖r n‖ ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) n]
  let x := ∑' n, f n
  refine ⟨x, fun n => ?_⟩
  let K := cyclicClosedSubmodule U (r n)
  let P := K.toSubmodule.starProjection
  have hP : P x = f n := by
    have hProj (m : ℕ) (hm : m ≠ n) : P (f m) = 0 := by
      change P ((c m : ℂ) • r m) = 0
      rw [map_smul]
      have hO := orthogonalCyclicResidual_orthogonal_to_other U v (Ne.symm hm)
      have hz : P (r m) = 0 := (Submodule.starProjection_apply_eq_zero_iff K.toSubmodule).mpr hO
      rw [hz, smul_zero]
    change P (∑' m, f m) = _
    rw [P.map_tsum hSumm, tsum_eq_single n hProj]
    apply Submodule.starProjection_eq_self_iff.mpr
    exact K.smul_mem _ (mem_cyclicClosedSubmodule U (r n))
  have hLe := dualVectorSpectralMeasure_starProjection_le U K (cyclicClosedSubmodule_invariant U _) x
  rw [show K.toSubmodule.starProjection x = f n from hP,
    show f n = (c n : ℂ) • r n from rfl, dualVectorSpectralMeasure_smul] at hLe
  intro A hA
  have h := hLe A
  rw [hA, Measure.smul_apply, smul_eq_mul] at h
  have hPos : 0 < ENNReal.ofReal (‖(c n : ℂ)‖ ^ 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hc n).le]
    exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hc n))
  exact (mul_eq_zero.mp (le_antisymm h bot_le)).resolve_left hPos.ne'

/-- Existence of the dominating vector used to define a maximal spectral type
in §2.3. The dense sequence itself need not consist of cyclically orthogonal
vectors; their orthogonal residuals provide the required decomposition. -/
theorem exists_isMaximalSpectralVector [SeparableSpace H] :
    ∃ x : H, IsMaximalSpectralVector U x := by
  obtain ⟨v, hv⟩ := exists_dense_seq H
  obtain ⟨x, hx⟩ := exists_vector_dominating_residual_measures U v
  refine ⟨x, fun y => ?_⟩
  let D := spectralAbsoluteContinuousSubmodule U (dualVectorSpectralMeasure U x)
  have hD : IsClosed (D : Set H) := spectralAbsoluteContinuousSubmodule_isClosed U _
  let D' : ClosedSubmodule ℂ H := ⟨D, hD⟩
  have hInv : IsInvariantSubmodule U D := spectralAbsoluteContinuousSubmodule_invariant U _
  have hLe (n : ℕ) : partialCyclicSubmodule U v n ≤ D' := by
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      rw [partialCyclicSubmodule_succ]
      exact sup_le ih (cyclicClosedSubmodule_le U _ D' hInv (hx n))
  have hRange : Set.range v ⊆ D := by
    rintro _ ⟨n, rfl⟩
    have hp : (partialCyclicSubmodule U v n).toSubmodule.starProjection (v n) ∈ D :=
      hLe n (Submodule.starProjection_apply_mem _ _)
    have hsum := D.add_mem hp (show orthogonalCyclicResidual U v n ∈ D from hx n)
    change (partialCyclicSubmodule U v n).toSubmodule.starProjection (v n) +
      (v n - (partialCyclicSubmodule U v n).toSubmodule.starProjection (v n)) ∈ D at hsum
    rwa [add_sub_cancel] at hsum
  have hy : y ∈ D := closure_minimal hRange hD (hv y)
  exact hy

end

end Mixing
end

/-! ## Mixing.WeakMixing -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/







/-! # Weak mixing and essential ultrafilters -/

section

open Filter Set
open scoped BigOperators InnerProductSpace Mixing Topology

namespace Mixing

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The finite-block density of a subset of the group. -/
noncomputable def finsetDensity (F : Finset G) (A : Set G) : ℝ := by
  classical
  exact ((F.filter fun g => g ∈ A).card : ℝ) / F.card

/-- A Følner sequence of nonempty finite subsets. Since the original block and
its translate have the same cardinality, the one-sided deficit used here is
half the symmetric-difference deficit. -/
def IsFolnerSequence (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧ ∀ a : G,
    Tendsto (fun n => finsetDensity (F n) {g | ∀ y ∈ F n, g ≠ a * y}) atTop (𝓝 0)

/-- The upper density is positive along at least one Følner sequence. -/
def HasPositiveFolnerDensity (A : Set G) : Prop :=
  ∃ F : ℕ → Finset G, IsFolnerSequence F ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ finsetDensity (F n) A

/-- The family Λ(G) from §3.3. -/
def essentialUltrafilters (G : Type*) [Group G] : Set (Ultrafilter G) :=
  {p | ∀ A ∈ p, HasPositiveFolnerDensity A}

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- Equation (8). Absolute diagonal matrix coefficients have zero Følner average. -/
def IsWeaklyMixing : Prop :=
  ∀ x : H, ∀ F : ℕ → Finset G, IsFolnerSequence F →
    Tendsto (fun n => (∑ g ∈ F n, ‖⟪x, U g x⟫_ℂ‖) / (F n).card) atTop (𝓝 0)

/-- A positive threshold on a set of positive Følner density gives a positive
lower bound for the averages on arbitrarily late blocks. -/
theorem not_tendsto_zero_of_hasPositiveFolnerDensity {f : G → ℝ} (hf : ∀ g, 0 ≤ f g)
    {δ : ℝ} (hδ : 0 < δ)
    (h : HasPositiveFolnerDensity {g | δ ≤ f g}) :
    ∃ F : ℕ → Finset G, IsFolnerSequence F ∧
      ¬ Tendsto (fun n => (∑ g ∈ F n, f g) / (F n).card) atTop (𝓝 0) := by
  classical
  obtain ⟨F, hF, ε, hε, hFreq⟩ := h
  refine ⟨F, hF, fun hlim => ?_⟩
  have hSmall := hlim.eventually_lt_const (mul_pos hδ hε)
  obtain ⟨n, hnLarge, hnSmall⟩ := (hFreq.and_eventually hSmall).exists
  have hBound : δ * finsetDensity (F n) {g | δ ≤ f g} ≤
      (∑ g ∈ F n, f g) / (F n).card := by
    rw [finsetDensity, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      δ * ((Finset.filter (fun g => δ ≤ f g) (F n)).card : ℝ) =
          ∑ _g ∈ (F n).filter (fun g => δ ≤ f g), δ := by simp [mul_comm]
      _ ≤ ∑ g ∈ (F n).filter (fun g => δ ≤ f g), f g :=
        Finset.sum_le_sum fun g hg => (Finset.mem_filter.mp hg).2
      _ ≤ ∑ g ∈ F n, f g :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g _ _ => hf g
  exact hnSmall.not_ge ((mul_le_mul_of_nonneg_left hnLarge hδ.le).trans hBound)

/-- Proposition 4, weak mixing implies Λ(G)-mixing. -/
theorem isUMixing_essential_of_isWeaklyMixing (hU : IsWeaklyMixing U) :
    IsUMixing U (essentialUltrafilters G) := by
  intro p hp
  apply ContinuousLinearMap.coe_injective
  rw [ContinuousLinearMap.toLinearMap_zero, ← inner_map_self_eq_zero]
  intro x
  have hlim := tendsto_ultrafilterOperator_coeff U p x x
  have hz : ⟪x, ultrafilterOperator U p x⟫_ℂ = 0 := by
    by_contra hz
    let δ := ‖⟪x, ultrafilterOperator U p x⟫_ℂ‖ / 2
    have hδ : 0 < δ := half_pos (norm_pos_iff.mpr hz)
    have hNorm := hlim.norm
    have hLarge : {g | δ ≤ ‖⟪x, U g x⟫_ℂ‖} ∈ p := by
      have hThreshold : δ < ‖⟪x, ultrafilterOperator U p x⟫_ℂ‖ :=
        half_lt_self (norm_pos_iff.mpr hz)
      filter_upwards [hNorm.eventually_const_lt hThreshold] with g hg
      exact le_of_lt hg
    obtain ⟨F, hF, hfail⟩ := not_tendsto_zero_of_hasPositiveFolnerDensity
      (fun _ => norm_nonneg _) hδ (hp _ hLarge)
    exact hfail (hU x F hF)
  rw [ContinuousLinearMap.coe_coe, ← inner_conj_symm, hz, map_zero]

section Densities

omit [Group G]

variable {A B : Set G} {F : ℕ → Finset G}

theorem finsetDensity_nonneg (E : Finset G) (A : Set G) : 0 ≤ finsetDensity E A := by
  unfold finsetDensity
  positivity

theorem finsetDensity_le_one (E : Finset G) (A : Set G) : finsetDensity E A ≤ 1 := by
  classical
  by_cases h : E.Nonempty
  · unfold finsetDensity
    rw [div_le_iff₀ (by exact_mod_cast h.card_pos), one_mul]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [finsetDensity]

theorem finsetDensity_mono (E : Finset G) (h : A ⊆ B) :
    finsetDensity E A ≤ finsetDensity E B := by
  classical
  unfold finsetDensity
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1, h (Finset.mem_filter.mp hx).2⟩)

theorem finsetDensity_union_le (E : Finset G) (A B : Set G) :
    finsetDensity E (A ∪ B) ≤ finsetDensity E A + finsetDensity E B := by
  classical
  simp only [finsetDensity, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_cast
  apply le_trans (b := (E.filter (· ∈ A) ∪ E.filter (· ∈ B)).card)
  · apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union] at hx ⊢
    tauto
  · exact Finset.card_union_le _ _

theorem finsetDensity_empty (E : Finset G) : finsetDensity E ∅ = 0 := by
  classical
  simp [finsetDensity]

/-- Sets whose complements have vanishing density along a fixed block sequence form a filter. -/
def densityOneFilter (F : ℕ → Finset G) : Filter G where
  sets := {A | Tendsto (fun n => finsetDensity (F n) Aᶜ) atTop (𝓝 0)}
  univ_sets := by
    simpa only [Set.mem_ofPred_eq, Set.compl_univ, finsetDensity_empty] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  sets_of_superset := fun {A B} hA hAB =>
    squeeze_zero (fun n => finsetDensity_nonneg (F n) Bᶜ)
      (fun n => finsetDensity_mono (F n) (Set.compl_subset_compl.mpr hAB)) hA
  inter_sets := fun {A B} hA hB => by
    change Tendsto (fun n => finsetDensity (F n) (A ∩ B)ᶜ) atTop (𝓝 0)
    rw [Set.compl_inter]
    have hlim := hA.add hB
    rw [add_zero] at hlim
    exact squeeze_zero (fun n => finsetDensity_nonneg (F n) _)
      (fun n => finsetDensity_union_le (F n) Aᶜ Bᶜ) hlim

theorem not_tendsto_finsetDensity_zero_iff :
    ¬ Tendsto (fun n => finsetDensity (F n) A) atTop (𝓝 0) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ finsetDensity (F n) A := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (finsetDensity_nonneg _ _),
    not_forall, not_eventually, not_lt, exists_prop]

/-- A positive density set belongs to some essential ultrafilter. -/
theorem exists_essentialUltrafilter_mem_of_hasPositiveFolnerDensity
    [Group G] (hA : HasPositiveFolnerDensity A) :
    ∃ p ∈ essentialUltrafilters G, A ∈ p := by
  obtain ⟨F, hF, hPos⟩ := hA
  have hNot := not_tendsto_finsetDensity_zero_iff.mpr hPos
  have hNe : NeBot (densityOneFilter F ⊓ 𝓟 A) := by
    refine Filter.inf_principal_neBot_iff.mpr fun B hB => ?_
    by_contra hNone
    have hSub : A ⊆ Bᶜ := fun a ha hb => hNone ⟨a, hb, ha⟩
    exact hNot (squeeze_zero (fun n => finsetDensity_nonneg (F n) A)
      (fun n => finsetDensity_mono (F n) hSub) hB)
  obtain ⟨p, hp⟩ := Filter.exists_ultrafilter_le (densityOneFilter F ⊓ 𝓟 A)
  refine ⟨p, ?_, le_principal_iff.mp (hp.trans inf_le_right)⟩
  intro S hS
  refine ⟨F, hF, not_tendsto_finsetDensity_zero_iff.mp ?_⟩
  intro hZero
  apply Filter.compl_notMem hS
  apply hp.trans inf_le_left
  change Tendsto (fun n => finsetDensity (F n) Sᶜᶜ) atTop (𝓝 0)
  simpa only [compl_compl] using hZero

theorem finsetDensity_threshold_bound_average {f : G → ℝ} {M δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ g, f g ≤ M) (E : Finset G) (hE : E.Nonempty) :
    (∑ g ∈ E, f g) / E.card ≤ δ + M * finsetDensity E {g | δ ≤ f g} := by
  classical
  have hCard : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  let A := E.filter fun g => δ ≤ f g
  have hSum : (∑ g ∈ E, f g) ≤ ∑ g ∈ E, (δ + if δ ≤ f g then M else 0) := by
    apply Finset.sum_le_sum
    intro g _
    by_cases hg : δ ≤ f g
    · rw [ite_eq_left hg]
      linarith [hf g]
    · rw [ite_eq_right hg, add_zero]
      exact le_of_lt (lt_of_not_ge hg)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hSum
  simp only [Finset.sum_const] at hSum
  have hSum' : (∑ g ∈ E, f g) ≤ (E.card : ℝ) * δ + (A.card : ℝ) * M := by
    simpa only [A, nsmul_eq_mul] using hSum
  apply (div_le_iff₀ hCard).mpr
  refine hSum'.trans_eq ?_
  change (E.card : ℝ) * δ + (A.card : ℝ) * M =
    (δ + M * ((A.card : ℝ) / E.card)) * E.card
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hCard.ne']
  ring

/-- A bounded nonnegative function has zero averages if all its positive threshold
sets have asymptotic density zero. -/
theorem tendsto_zero_average_of_finsetDensity_threshold_zero {f : G → ℝ} {M : ℝ}
    (hf : ∀ g, 0 ≤ f g) (hfM : ∀ g, f g ≤ M) (hF : ∀ n, (F n).Nonempty)
    (h : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => finsetDensity (F n) {g | δ ≤ f g}) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ g ∈ F n, f g) / (F n).card) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hLim := (tendsto_const_nhds (x := M)).mul (h (ε / 2) (half_pos hε))
  rw [mul_zero] at hLim
  filter_upwards [hLim.eventually_lt_const (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun g _ => hf g)
    (Nat.cast_nonneg _))]
  linarith [finsetDensity_threshold_bound_average (f := f) (half_pos hε).le hfM
    (F n) (hF n)]

end Densities

/-- The frequent positive lower bound in the definition is equivalent to the
strictly positive limsup of the paper's finite-block densities. -/
theorem hasPositiveFolnerDensity_iff_limsup_pos (A : Set G) :
    HasPositiveFolnerDensity A ↔ ∃ F : ℕ → Finset G, IsFolnerSequence F ∧
      0 < Filter.limsup (fun n => finsetDensity (F n) A) atTop := by
  constructor
  · rintro ⟨F, hF, ε, hε, hfreq⟩
    have hbounded := isBoundedUnder_of_eventually_le
      (f := (atTop : Filter ℕ)) (.of_forall fun n => finsetDensity_le_one (F n) A)
    exact ⟨F, hF, hε.trans_le (le_limsup_of_frequently_le hfreq hbounded)⟩
  · rintro ⟨F, hF, hpos⟩
    obtain ⟨ε, hε, hlt⟩ := exists_between hpos
    have hc := isCoboundedUnder_le_of_eventually_le (atTop : Filter ℕ)
      (.of_forall fun n => finsetDensity_nonneg (F n) A)
    exact ⟨F, hF, ε, hε, (frequently_lt_of_lt_limsup hc hlt).mono fun _ => le_of_lt⟩

/-- Proposition 4(i), testing the family Λ(G) is equivalent to weak mixing. -/
theorem isWeaklyMixing_iff_isUMixing_essential :
    IsWeaklyMixing U ↔ IsUMixing U (essentialUltrafilters G) := by
  refine ⟨isUMixing_essential_of_isWeaklyMixing U, ?_⟩
  intro hU x F hF
  have hbound (g : G) : ‖⟪x, U g x⟫_ℂ‖ ≤ ‖x‖ * ‖x‖ := by
    simpa only [(U g).norm_map] using norm_inner_le_norm x (U g x)
  apply tendsto_zero_average_of_finsetDensity_threshold_zero (fun _ => norm_nonneg _) hbound hF.1
  intro δ hδ
  by_contra hz
  obtain ⟨p, hp, hA⟩ := exists_essentialUltrafilter_mem_of_hasPositiveFolnerDensity
    ⟨F, hF, not_tendsto_finsetDensity_zero_iff.mp hz⟩
  have hlim := (tendsto_ultrafilterOperator_coeff U p x x).norm
  rw [hU p hp, zero_apply, inner_zero_right, norm_zero] at hlim
  have hA' : ∀ᶠ g in (p : Filter G), δ ≤ ‖⟪x, U g x⟫_ℂ‖ := hA
  obtain ⟨g, hg, hsmall⟩ := (hA'.and (hlim.eventually_lt_const hδ)).exists
  exact hsmall.not_ge hg

end Mixing
end

/-! ## Mixing.FolnerExistence -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/








/-! # Finite Følner blocks for countable abelian groups -/

section

open Filter Set
open scoped BigOperators Topology

namespace Mixing

variable {G : Type*} [CommGroup G]

noncomputable def powerBox (S : Finset G) (n : ℕ) : Finset G := by
  classical
  exact Finset.univ.image (fun f : ↥S → Fin (n + 1) =>
    ∏ a : ↥S, (a : G) ^ (f a : ℕ))

theorem powerBox_nonempty (S : Finset G) (n : ℕ) : (powerBox S n).Nonempty := by
  classical
  unfold powerBox
  exact ⟨_, Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, rfl⟩⟩

theorem powerBox_card_le (S : Finset G) (n : ℕ) :
    (powerBox S n).card ≤ (n + 1) ^ S.card := by
  classical
  unfold powerBox
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

theorem powerBox_subset_succ (S : Finset G) (n : ℕ) : powerBox S n ⊆ powerBox S (n + 1) := by
  classical
  unfold powerBox
  rintro x hx
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨fun a => (f a).castSucc, Finset.mem_univ _, rfl⟩

theorem mul_mem_powerBox_succ (S : Finset G) (n : ℕ) (a : G) (ha : a ∈ S)
    {x : G} (hx : x ∈ powerBox S n) : a * x ∈ powerBox S (n + 1) := by
  classical
  unfold powerBox at hx ⊢
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
  let i : S := ⟨a, ha⟩
  let f' (j : S) : Fin (n + 1 + 1) :=
    ⟨(f j : ℕ) + if j = i then 1 else 0, by
      have h := (f j).isLt
      split <;> omega⟩
  refine Finset.mem_image.mpr ⟨f', Finset.mem_univ _, ?_⟩
  simp only [f', pow_add, Finset.prod_mul_distrib]
  have h := Finset.prod_ite_eq' Finset.univ i (fun j : S => (j : G))
  simp only [Finset.mem_univ, ite_true] at h
  have he : (∏ j : S, (j : G) ^ (if j = i then 1 else 0)) = a := by
    simp only [apply_ite, pow_one, pow_zero]
    simpa only [i] using h
  rw [he, mul_comm]

theorem exists_powerBox_small_growth (S : Finset G) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ((powerBox S (n + 1)).card : ℝ) ≤ (1 + ε) * (powerBox S n).card := by
  by_contra! hNot
  have hLower (n : ℕ) : (1 + ε) ^ n ≤ ((powerBox S n).card : ℝ) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact_mod_cast (powerBox_nonempty S 0).card_pos
    | succ n ih =>
      rw [pow_succ, mul_comm]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hNot n).le
  have hUpper (n : ℕ) : ((powerBox S n).card : ℝ) ≤ (n + 1 : ℝ) ^ S.card := by
    exact_mod_cast powerBox_card_le S n
  have hLim : Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ S.card / (1 + ε) ^ (n + 1))
      atTop (𝓝 0) := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt S.card (r := 1 + ε)
      (by linarith)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have hEv := hLim.eventually_lt_const (show 0 < (1 + ε)⁻¹ by positivity)
  obtain ⟨n, hn⟩ := hEv.exists
  have hGe : (1 + ε)⁻¹ ≤ (n + 1 : ℝ) ^ S.card / (1 + ε) ^ (n + 1) := by
    rw [pow_succ, ← div_div, inv_eq_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using (hLower n).trans (hUpper n))
  exact hn.not_ge hGe

theorem exists_finite_block_small_deficit (S : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset G, E.Nonempty ∧ ∀ a ∈ S,
      finsetDensity E {g | ∀ y ∈ E, g ≠ a * y} ≤ ε := by
  classical
  obtain ⟨n, hn⟩ := exists_powerBox_small_growth S ε hε
  let E := powerBox S n
  have hE : E.Nonempty := powerBox_nonempty _ _
  refine ⟨E, hE, ?_⟩
  intro a ha
  let T := E.image (a * ·)
  have hT : T.card = E.card := Finset.card_image_of_injective _ (mul_right_injective a)
  have hSub : E ∪ T ⊆ powerBox S (n + 1) := by
    apply Finset.union_subset (powerBox_subset_succ S n)
    rintro _ hg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
    exact mul_mem_powerBox_succ S n a ha hx
  have hBound : ((E \ T).card : ℝ) + E.card ≤ ((powerBox S (n + 1)).card : ℝ) := by
    have h := Finset.card_sdiff_add_card E T
    rw [hT] at h
    exact_mod_cast h.le.trans (Finset.card_le_card hSub)
  unfold finsetDensity
  rw [div_le_iff₀ (by exact_mod_cast hE.card_pos)]
  refine le_trans (b := ((E \ T).card : ℝ)) ?_ ?_
  · norm_cast
    apply Finset.card_le_card
    intro g hg
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_sdiff, T, Finset.mem_image,
      not_exists, not_and] at hg ⊢
    tauto
  change ((powerBox S (n + 1)).card : ℝ) ≤ (1 + ε) * (E.card : ℝ) at hn
  linarith

/-- Every countable abelian group admits a Følner sequence of finite nonempty blocks. -/
theorem exists_isFolnerSequence [Countable G] : ∃ F : ℕ → Finset G, IsFolnerSequence F := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat G
  let S (n : ℕ) := (Finset.range n).preimage e he.injOn
  choose F hF hDef using fun n : ℕ => exists_finite_block_small_deficit (S n)
    (ε := 1 / (n + 1)) (by positivity)
  refine ⟨F, hF, fun a => ?_⟩
  apply squeeze_zero' (f := fun n => finsetDensity (F n) {g | ∀ y ∈ F n, g ≠ a * y})
    (.of_forall fun n => finsetDensity_nonneg _ _) _ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop (e a)] with n hn
  exact hDef n a (by simpa [S] using hn)

end Mixing
end

/-! ## Mixing.SupportingJdLG.MeasuredMeans -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/






/-!
# Means on essentially bounded measurable functions

The positive functional and the return-time arguments in Theorem 4.2 of
arXiv:2509.24003v3 use Mathlib's real `Lp` at exponent `∞`. This works for
infinite base measure and requires no countable additivity of the mean.
-/

section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Mixing.JdLGBridge

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- Constant functions are essentially bounded on an arbitrary measure space. -/
theorem memLp_top_constant (c : ℝ) : MemLp (fun _ : S ↦ c) ∞ μ :=
  memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (ae_of_all _ fun _ ↦ le_rfl)

/-- A positive normalized linear functional on real `L∞(μ)`. Positivity is
expressed using the almost everywhere order on representatives. -/
structure MeasuredMean (μ : Measure S) where
  functional : Lp ℝ ∞ μ →ₗ[ℝ] ℝ
  monotone' : ∀ a b, (∀ᵐ x ∂μ, a x ≤ b x) → functional a ≤ functional b
  unit' : functional ((memLp_top_constant (μ := μ) 1).toLp (fun _ ↦ 1)) = 1

namespace MeasuredMean

variable (m : MeasuredMean μ)

/-- Evaluate the mean on an essentially bounded measurable representative. -/
noncomputable def value (f : S → ℝ) (hf : MemLp f ∞ μ) : ℝ := m.functional (hf.toLp f)

theorem value_congr_ae {f g : S → ℝ} {hf : MemLp f ∞ μ} {hg : MemLp g ∞ μ}
    (h : f =ᵐ[μ] g) : m.value f hf = m.value g hg := by
  apply congrArg m.functional
  exact Lp.ext ((MemLp.coeFn_toLp hf).trans (h.trans (MemLp.coeFn_toLp hg).symm))

theorem value_mono {f g : S → ℝ} {hf : MemLp f ∞ μ} {hg : MemLp g ∞ μ}
    (h : ∀ᵐ x ∂μ, f x ≤ g x) : m.value f hf ≤ m.value g hg := by
  apply m.monotone'
  filter_upwards [h, MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg] with x hx hfx hgx
  rwa [hfx, hgx]

theorem value_add {f g : S → ℝ} (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) :
    m.value (f + g) (hf.add hg) = m.value f hf + m.value g hg := by
  exact (congrArg m.functional (MemLp.toLp_add hf hg)).trans (map_add m.functional _ _)

theorem value_smul (c : ℝ) {f : S → ℝ} (hf : MemLp f ∞ μ) :
    m.value (c • f) (hf.const_smul c) = c * m.value f hf := by
  exact (congrArg m.functional (MemLp.toLp_const_smul c hf)).trans (map_smul m.functional c _)

theorem value_one : m.value (fun _ ↦ 1) (memLp_top_constant 1) = 1 := m.unit'

theorem value_constant (c : ℝ) : m.value (fun _ ↦ c) (memLp_top_constant c) = c := by
  calc
    _ = m.value (c • (fun _ ↦ 1)) ((memLp_top_constant 1).const_smul c) :=
      m.value_congr_ae (ae_of_all _ fun _ ↦ (mul_one c).symm)
    _ = c * m.value (fun _ ↦ 1) (memLp_top_constant 1) := m.value_smul c _
    _ = c := by rw [m.value_one, mul_one]

theorem value_nonneg {f : S → ℝ} (hf : MemLp f ∞ μ) (h : ∀ᵐ x ∂μ, 0 ≤ f x) :
    0 ≤ m.value f hf := by
  rw [← m.value_constant 0]
  exact m.value_mono h

theorem memLp_indicator_one {A : Set S} (hA : MeasurableSet A) :
    MemLp (A.indicator (fun _ ↦ (1 : ℝ))) ∞ μ := by
  have hm : Measurable (A.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hA
  apply memLp_top_of_bound hm.aestronglyMeasurable 1
  exact ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ A <;> simp [hx]

/-- The mass of a measurable set is the value of its indicator. -/
noncomputable def mass (A : Set S) (hA : MeasurableSet A) : ℝ :=
  m.value (A.indicator (fun _ ↦ 1)) (memLp_indicator_one hA)

theorem mass_nonneg {A : Set S} (hA : MeasurableSet A) : 0 ≤ m.mass A hA := by
  refine m.value_nonneg _ (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ A <;> simp [hx]

theorem mass_mono {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : A ⊆ B) :
    m.mass A hA ≤ m.mass B hB := by
  apply m.value_mono
  refine ae_of_all _ fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp [hx, h hx]
  · by_cases hy : x ∈ B <;> simp [hx, hy]

theorem mass_univ : m.mass Set.univ MeasurableSet.univ = 1 := by
  rw [← m.value_one]
  apply m.value_congr_ae
  exact ae_of_all _ fun x ↦ Set.indicator_of_mem (Set.mem_univ x) _

theorem mass_le_one {A : Set S} (hA : MeasurableSet A) : m.mass A hA ≤ 1 :=
  (m.mass_mono hA MeasurableSet.univ (subset_univ A)).trans_eq m.mass_univ

theorem mass_compl_add {A : Set S} (hA : MeasurableSet A) :
    m.mass A hA + m.mass Aᶜ hA.compl = 1 := by
  calc
    _ = m.value _ ((memLp_indicator_one hA).add (memLp_indicator_one hA.compl)) :=
      (m.value_add _ _).symm
    _ = m.value (fun _ ↦ 1) (memLp_top_constant 1) := by
      apply m.value_congr_ae
      refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ A <;> simp [Pi.add_apply, hx]
    _ = 1 := m.value_one

theorem mass_union_le {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    m.mass (A ∪ B) (hA.union hB) ≤ m.mass A hA + m.mass B hB := by
  refine le_trans ?_ (m.value_add (memLp_indicator_one hA) (memLp_indicator_one hB)).le
  apply m.value_mono
  refine ae_of_all _ fun x ↦ ?_
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
    simp [Pi.add_apply, ha, hb]

theorem mass_inter_eq_one {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : m.mass A hA = 1) (hb : m.mass B hB = 1) : m.mass (A ∩ B) (hA.inter hB) = 1 := by
  have ha' : m.mass Aᶜ hA.compl = 0 := by linarith [m.mass_compl_add hA]
  have hb' : m.mass Bᶜ hB.compl = 0 := by linarith [m.mass_compl_add hB]
  have hz : m.mass (Aᶜ ∪ Bᶜ) (hA.compl.union hB.compl) = 0 := by
    apply le_antisymm _ (m.mass_nonneg (hA.compl.union hB.compl))
    simpa only [ha', hb', zero_add] using m.mass_union_le hA.compl hB.compl
  have hz' : m.mass (A ∩ B)ᶜ (hA.inter hB).compl = 0 := by
    simpa only [compl_inter] using hz
  linarith [m.mass_compl_add (hA.inter hB)]

/-- Supersets of measurable sets of full mean form a filter. -/
noncomputable def fullMassFilter : Filter S where
  sets := {A | ∃ B : Set S, ∃ hB : MeasurableSet B, m.mass B hB = 1 ∧ B ⊆ A}
  univ_sets := ⟨Set.univ, MeasurableSet.univ, m.mass_univ, Subset.rfl⟩
  sets_of_superset := fun ⟨B, hB, hm, hsub⟩ h ↦ ⟨B, hB, hm, hsub.trans h⟩
  inter_sets := fun ⟨A, hA, ha, hsubA⟩ ⟨B, hB, hb, hsubB⟩ ↦
    ⟨A ∩ B, hA.inter hB, m.mass_inter_eq_one hA hB ha hb, inter_subset_inter hsubA hsubB⟩

theorem mem_fullMassFilter_iff {A : Set S} (hA : MeasurableSet A) :
    A ∈ m.fullMassFilter ↔ m.mass A hA = 1 := by
  constructor
  · rintro ⟨B, hB, hb, hsub⟩
    exact le_antisymm (m.mass_le_one hA) (hb ▸ m.mass_mono hB hA hsub)
  · exact fun h ↦ ⟨A, hA, h, Subset.rfl⟩

/-- A left-invariant mean has the same value on a function and each of its
left translates. The measured-semigroup hypotheses ensure the translates
admit the indicated `L∞` representatives. -/
def IsLeftInvariant [Mul S] : Prop :=
  ∀ (s : S) (f : S → ℝ) (hf : MemLp f ∞ μ) (ht : MemLp (f ∘ (s * ·)) ∞ μ),
    m.value (f ∘ (s * ·)) ht = m.value f hf

/-- The Markov-inequality and boundedness arguments from Theorem 4.2(ii) and
(iii), applied to one nonnegative test function. -/
theorem value_eq_zero_iff_mass_tail_eq_zero {f : S → ℝ} (hfm : Measurable f)
    (hf : MemLp f ∞ μ) (hnonneg : ∀ x, 0 ≤ f x) (C : ℝ) (hbound : ∀ x, f x ≤ C) :
    m.value f hf = 0 ↔ ∀ ε : ℝ, 0 < ε →
      m.mass {x | ε ≤ f x} (measurableSet_le measurable_const hfm) = 0 := by
  constructor
  · intro h ε hε
    let A : Set S := {x | ε ≤ f x}
    have hA : MeasurableSet A := measurableSet_le measurable_const hfm
    have hmono : ε * m.mass A hA ≤ m.value f hf := by
      rw [mass, ← m.value_smul]
      apply m.value_mono
      refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ A
      · have hfx : ε ≤ f x := hx
        simpa only [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hx, mul_one] using hfx
      · simpa only [Pi.smul_apply, smul_eq_mul, Set.indicator_of_notMem hx, mul_zero]
          using hnonneg x
    rw [h] at hmono
    exact le_antisymm (nonpos_of_mul_nonpos_right hmono hε) (m.mass_nonneg hA)
  · intro h
    apply le_antisymm _ (m.value_nonneg hf (ae_of_all _ hnonneg))
    apply le_of_forall_pos_le_add
    intro ε hε
    let A : Set S := {x | ε ≤ f x}
    have hA : MeasurableSet A := measurableSet_le measurable_const hfm
    have hmono : m.value f hf ≤ ε + C * m.mass A hA := by
      rw [mass, ← m.value_smul, ← m.value_constant ε, ← m.value_add]
      apply m.value_mono
      refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ A
      · simp only [Pi.add_apply, Pi.smul_apply, Set.indicator_of_mem hx, smul_eq_mul, mul_one]
        linarith [hbound x]
      · have hlt : f x < ε := lt_of_not_ge hx
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply, hx] using hlt.le
    have hzero : m.mass A hA = 0 := h ε hε
    simpa [hzero] using hmono

end MeasuredMean
end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.MeasuredReturns -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/






/-!
# Coefficient moments and weak returns for a measured mean

The argument for Theorem 4.2(ii) and (iii) uses the topology induced by all
dual evaluations. A positive normalized mean gives a full-mass filter, so
the topology supplies all finite intersections of coefficient tests.
-/

section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Mixing.JdLGBridge.MeasuredMean

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
  (m : MeasuredMean μ)

/-- When all open preimages are measurable, convergence in the full-mass
filter is the assertion that each neighborhood has return mass one. -/
theorem tendsto_fullMassFilter_iff {X : Type*} [TopologicalSpace X]
    (φ : S → X) (y : X) (hφ : ∀ U : Set X, IsOpen U → MeasurableSet (φ ⁻¹' U)) :
    Tendsto φ m.fullMassFilter (𝓝 y) ↔
      ∀ U : Set X, ∀ hU : IsOpen U, y ∈ U → m.mass (φ ⁻¹' U) (hφ U hU) = 1 := by
  constructor
  · intro h U hU hy
    exact (m.mem_fullMassFilter_iff (hφ U hU)).1 ((tendsto_def.1 h) U (hU.mem_nhds hy))
  · intro h
    apply tendsto_def.2
    intro V hV
    obtain ⟨U, hUV, hU, hy⟩ := mem_nhds_iff.1 hV
    have hmem := (m.mem_fullMassFilter_iff (hφ U hU)).2 (h U hU hy)
    exact m.fullMassFilter.sets_of_superset hmem (preimage_mono hUV)

private theorem mass_strictThreshold_eq_one_iff {f : S → ℝ} (hf : Measurable f) (ε : ℝ) :
    m.mass {s | f s < ε} (measurableSet_lt hf measurable_const) = 1 ↔
      m.mass {s | ε ≤ f s} (measurableSet_le measurable_const hf) = 0 := by
  have heq : {s | f s < ε}ᶜ = {s | ε ≤ f s} := by
    ext s
    simp
  have h := m.mass_compl_add (measurableSet_lt hf (measurable_const (a := ε)))
  have h' : m.mass {s | f s < ε} (measurableSet_lt hf measurable_const) +
      m.mass {s | ε ≤ f s} (measurableSet_le measurable_const hf) = 1 := by
    simpa only [heq] using h
  constructor <;> intro h₀ <;> linarith

/-- The positive-power moment of the absolute value of a bounded measurable
function is an actual `L∞` element. -/
theorem memLp_norm_rpow {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {g : S → F} (hg : Measurable g) {p : ℝ} (hp : 0 < p)
    {C : ℝ} (hC : ∀ s, ‖g s‖ ≤ C) : MemLp (fun s ↦ ‖g s‖ ^ p) ∞ μ := by
  have hm := (Real.continuous_rpow_const hp.le).measurable.comp hg.norm
  refine memLp_top_of_bound hm.aestronglyMeasurable (C ^ p) (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (hC s) hp.le

/-- Vanishing of one positive-power moment is equivalent to convergence to
zero in the mean filter for the underlying bounded scalar coefficient. -/
theorem norm_rpow_value_eq_zero_iff {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F]
    {g : S → F} (hg : Measurable g) {p : ℝ} (hp : 0 < p) {C : ℝ} (hC : ∀ s, ‖g s‖ ≤ C) :
    m.value (fun s ↦ ‖g s‖ ^ p) (memLp_norm_rpow hg hp hC) = 0 ↔
      Tendsto g m.fullMassFilter (𝓝 0) := by
  let f : S → ℝ := fun s ↦ ‖g s‖ ^ p
  have hfm : Measurable f := (Real.continuous_rpow_const hp.le).measurable.comp hg.norm
  have hnonneg (s : S) : 0 ≤ f s := Real.rpow_nonneg (norm_nonneg _) p
  have hfC (s : S) : f s ≤ C ^ p := Real.rpow_le_rpow (norm_nonneg _) (hC s) hp.le
  rw [m.value_eq_zero_iff_mass_tail_eq_zero hfm (memLp_norm_rpow hg hp hC) hnonneg _ hfC]
  constructor
  · intro h
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hpε : 0 < ε ^ p := Real.rpow_pos_of_pos hε _
    have hmeas := measurableSet_lt hfm (measurable_const (a := ε ^ p))
    have hset := (m.mem_fullMassFilter_iff hmeas).2
      ((m.mass_strictThreshold_eq_one_iff hfm (ε ^ p)).2 (h _ hpε))
    exact m.fullMassFilter.sets_of_superset hset fun s hs ↦ by
      change dist (g s) 0 < ε
      rw [dist_zero_right]
      exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp).1 hs
  · intro h ε hε
    have hmeas := measurableSet_lt hfm (measurable_const (a := ε))
    apply (m.mass_strictThreshold_eq_one_iff hfm ε).1
    apply (m.mem_fullMassFilter_iff hmeas).1
    have hroot : 0 < ε ^ p⁻¹ := Real.rpow_pos_of_pos hε _
    have ht := Metric.tendsto_nhds.1 h (ε ^ p⁻¹) hroot
    exact m.fullMassFilter.sets_of_superset ht fun s hs ↦ by
      change dist (g s) 0 < ε ^ p⁻¹ at hs
      rw [dist_zero_right] at hs
      change ‖g s‖ ^ p < ε
      have hlt := (Real.rpow_lt_rpow_iff (norm_nonneg _) hroot.le hp).2 hs
      rwa [← Real.rpow_mul hε.le, inv_mul_cancel₀ hp.ne', Real.rpow_one] at hlt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The equivalence of Theorem 4.2(ii) and (iii). The hypotheses are the
measurability and boundedness of the indicated tests. The left-invariance of
the mean is needed for its comparison with almost weak stability. -/
theorem weakReturns_iff_coefficientMoments (φ : S → E)
    (hopen : ∀ U : Set (WeakSpace ℂ E), IsOpen U →
      MeasurableSet ((fun s ↦ toWeakSpace ℂ E (φ s)) ⁻¹' U))
    (hmeas : ∀ f : StrongDual ℂ E, Measurable fun s ↦ f (φ s))
    (C : StrongDual ℂ E → ℝ) (hC : ∀ f : StrongDual ℂ E, ∀ s, ‖f (φ s)‖ ≤ C f)
    (p : ℝ) (hp : 0 < p) :
    (∀ U : Set (WeakSpace ℂ E), ∀ hU : IsOpen U, 0 ∈ U →
      m.mass ((fun s ↦ toWeakSpace ℂ E (φ s)) ⁻¹' U) (hopen U hU) = 1) ↔
      ∀ f : StrongDual ℂ E,
        m.value (fun s ↦ ‖f (φ s)‖ ^ p) (memLp_norm_rpow (hmeas f) hp (hC f)) = 0 := by
  rw [← m.tendsto_fullMassFilter_iff _ _ hopen]
  have hi : Function.Injective (topDualPairing ℂ E).flip :=
    separatingDual_iff_injective.mp (inferInstance : SeparatingDual ℂ E)
  have hweak := WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℂ E).flip hi
    (f := fun s ↦ φ s) (x := 0) (l := m.fullMassFilter)
  refine hweak.trans ?_
  change (∀ f : StrongDual ℂ E, Tendsto (fun s ↦ f (φ s)) m.fullMassFilter (𝓝 (f 0))) ↔ _
  simp only [map_zero]
  exact forall_congr' fun f ↦ (m.norm_rpow_value_eq_zero_iff (hmeas f) hp (hC f)).symm

end Mixing.JdLGBridge.MeasuredMean
end

/-! ## Mixing.SupportingJdLG.SeparateAveraging -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/








/-!
# Averaging a separately continuous function on compact spaces

The sequential selection lemma gives a pointwise approximating sequence from
any prescribed subset. It permits ordinary dominated convergence in the
passage from invariance on a dense representing semigroup to invariance on
its weak operator closure.
-/

section

open Filter MeasureTheory Set
open scoped Topology

namespace Mixing.JdLGBridge

section Selection

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y]

omit [TopologicalSpace X] [CompactSpace X] in
private theorem finite_samples (F : X → Y → ℝ) (hF : ∀ x, Continuous (F x))
    (A : Finset X) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset Y, ∀ y, ∃ z ∈ C, ∀ a ∈ A, dist (F a y) (F a z) < ε := by
  let U (z : Y) : Set Y := ⋂ a ∈ A, F a ⁻¹' Metric.ball (F a z) ε
  have hU (z : Y) : IsOpen (U z) :=
    isOpen_biInter_finset fun a _ ↦ Metric.isOpen_ball.preimage (hF a)
  have hcover : (Set.univ : Set Y) ⊆ ⋃ z, U z := by
    intro y _
    exact mem_iUnion.2 ⟨y, mem_iInter.2 fun _ ↦
      mem_iInter.2 fun _ ↦ Metric.mem_ball_self hε⟩
  obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  refine ⟨C, fun y ↦ ?_⟩
  obtain ⟨z, hz⟩ := mem_iUnion.1 (hC (mem_univ y))
  obtain ⟨hzC, hy⟩ := mem_iUnion.1 hz
  exact ⟨z, hzC, fun a ha ↦ mem_iInter.1 (mem_iInter.1 hy a) ha⟩

omit [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y] in
private theorem approx_from_closure (F : X → Y → ℝ)
    (hF : ∀ y, Continuous fun x ↦ F x y) {D : Set X} {x : X} (hx : x ∈ closure D)
    (C : Finset Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ D, ∀ z ∈ C, dist (F a z) (F x z) < ε := by
  let U : Set X := ⋂ z ∈ C, (fun a ↦ F a z) ⁻¹' Metric.ball (F x z) ε
  have hU : IsOpen U := isOpen_biInter_finset fun z _ ↦ Metric.isOpen_ball.preimage (hF z)
  have hxU : x ∈ U := mem_iInter.2 fun _ ↦ mem_iInter.2 fun _ ↦ Metric.mem_ball_self hε
  obtain ⟨a, haU, haD⟩ := (mem_closure_iff.1 hx) U hU hxU
  exact ⟨a, haD, fun z hz ↦ mem_iInter.1 (mem_iInter.1 haU z) hz⟩

private theorem cluster_eq_of_dist_lt {Z : Type*} [TopologicalSpace Z] {u : ℕ → Z}
    {z : Z} (hz : MapClusterPt z atTop u) {g : Z → ℝ} (hg : Continuous g)
    {b : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hsmall : ∀ᶠ n in atTop, dist (g (u n)) b < ε n) : g z = b := by
  by_contra hn
  have hp : 0 < dist (g z) b / 2 := half_pos (dist_pos.2 hn)
  have hf : ∃ᶠ n in atTop, dist (g z) b / 2 < dist (g (u n)) b :=
    hz.frequently ((hg.continuousAt.dist continuousAt_const)
      (lt_mem_nhds (half_lt_self (dist_pos.2 hn))))
  have he := hε.eventually (gt_mem_nhds hp)
  obtain ⟨n, hlarge, hnSmall, hnε⟩ := (hf.and_eventually (hsmall.and he)).exists
  exact (not_lt_of_ge (hnε.le.trans hlarge.le)) hnSmall

/-- This version of the Grothendieck sequential selection argument works for
compact spaces that need not be metrizable. -/
theorem exists_seq_pointwise_of_mem_closure_of_separatelyContinuous
    (F : X → Y → ℝ) (hleft : ∀ y, Continuous fun x ↦ F x y)
    (hright : ∀ x, Continuous (F x)) {D : Set X} {x : X} (hx : x ∈ closure D) :
    ∃ a : ℕ → X, (∀ n, a n ∈ D) ∧ ∀ y, Tendsto (fun n ↦ F (a n) y) atTop (𝓝 (F x y)) := by
  classical
  let ε : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hεpos (n : ℕ) : 0 < ε n := pow_pos (by norm_num) n
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hx₀ := approx_from_closure F hleft hx ∅ (hεpos 0)
  let Sample (n : ℕ) (A : Finset X) : Finset Y :=
    (finite_samples F hright A (hεpos n)).choose
  let Pick (n : ℕ) (C : Finset Y) : X :=
    (approx_from_closure F hleft hx C (hεpos n)).choose
  let state : ℕ → X × Finset X × Finset Y := fun n ↦ Nat.rec
    (hx₀.choose, {x, hx₀.choose}, ∅)
    (fun k prev ↦
      let C := prev.2.2 ∪ Sample k prev.2.1
      let a := Pick k C
      (a, insert a prev.2.1, C)) n
  let a (n : ℕ) : X := (state n).1
  let A (n : ℕ) : Finset X := (state n).2.1
  let C (n : ℕ) : Finset Y := (state n).2.2
  have hC (n : ℕ) : C (n + 1) = C n ∪ Sample n (A n) := rfl
  have ha (n : ℕ) : a (n + 1) = Pick n (C (n + 1)) := rfl
  have hA (n : ℕ) : A (n + 1) = insert (a (n + 1)) (A n) := rfl
  have hAmono : Monotone A := monotone_nat_of_le_succ fun n ↦ by
    rw [hA]
    exact Finset.subset_insert _ _
  have hCmono : Monotone C := monotone_nat_of_le_succ fun n ↦ by
    rw [hC]
    exact Finset.subset_union_left
  have hxA (n : ℕ) : x ∈ A n := hAmono (Nat.zero_le n) (Finset.mem_insert_self _ _)
  have haA (n : ℕ) : a n ∈ A n := by
    cases n with
    | zero => exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    | succ n => rw [hA]; exact Finset.mem_insert_self _ _
  refine ⟨a, ?_, fun y ↦ ?_⟩
  · intro n
    cases n with
    | zero => exact hx₀.choose_spec.1
    | succ n =>
      rw [ha]
      exact (approx_from_closure F hleft hx (C (n + 1)) (hεpos n)).choose_spec.1
  have hsample (n : ℕ) := (finite_samples F hright (A n) (hεpos n)).choose_spec y
  let z (n : ℕ) : Y := (hsample n).choose
  have hzC (n : ℕ) : z n ∈ C (n + 1) := by
    rw [hC]
    exact Finset.mem_union_right _ (hsample n).choose_spec.1
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, MapClusterPt z₀ atTop z :=
    exists_clusterPt_of_compactSpace (map z atTop)
  have htest {b : X} (i : ℕ) (hb : b ∈ A i) : F b z₀ = F b y := by
    apply cluster_eq_of_dist_lt hz₀ (hright b) hε
    filter_upwards [eventually_ge_atTop i] with n hin
    rw [dist_comm]
    exact (hsample n).choose_spec.2 b (hAmono hin hb)
  have hxz : F x z₀ = F x y := htest 0 (hxA 0)
  have hcluster (w : X) (hw : MapClusterPt w atTop a) : F w y = F x y := by
    have hsample_equal (i : ℕ) : F w (z i) = F x (z i) := by
      have hshift : MapClusterPt w atTop (a ∘ (fun n : ℕ ↦ n + 1)) ↔
          MapClusterPt w (map (fun n : ℕ ↦ n + 1) atTop) a := mapClusterPt_comp
      have hws : MapClusterPt w atTop (fun n ↦ a (n + 1)) :=
        hshift.2 (by rwa [map_add_atTop_eq_nat])
      apply cluster_eq_of_dist_lt hws (hleft (z i)) hε
      filter_upwards [eventually_ge_atTop i] with n hin
      rw [ha]
      exact (approx_from_closure F hleft hx (C (n + 1)) (hεpos n)).choose_spec.2
        (z i) (hCmono (Nat.succ_le_succ hin) (hzC i))
    have hwz : F w z₀ = F x z₀ :=
      (isClosed_eq (hright w) (hright x)).mem_of_mapClusterPt hz₀
        (Eventually.of_forall hsample_equal)
    have hwy : F w z₀ = F w y :=
      (isClosed_eq (hleft z₀) (hleft y)).mem_of_mapClusterPt hw
        (Eventually.of_forall fun n ↦ htest n (haA n))
    exact hwy.symm.trans (hwz.trans hxz)
  have hnear : Tendsto a atTop (𝓝ˢ { w | F w y = F x y }) :=
    isCompact_univ.tendsto_nhdsSet_of_mapClusterPt (Eventually.of_forall fun _ ↦ mem_univ _)
      fun w _ hw ↦ hcluster w hw
  apply Metric.tendsto_nhds.2
  intro δ hδ
  exact hnear.eventually ((Metric.isOpen_ball.preimage (hleft y)).mem_nhdsSet.2
    fun w (hw : F w y = F x y) ↦ by
      change F w y ∈ Metric.ball (F x y) δ
      rw [hw]
      exact Metric.mem_ball_self hδ)

/-- Integration against a finite measure preserves continuity of the
other variable of a bounded separately continuous real function. -/
theorem continuous_integral_of_separatelyContinuous [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (F : X → Y → ℝ)
    (hleft : ∀ y, Continuous fun x ↦ F x y) (hright : ∀ x, Continuous (F x))
    (M : ℝ) (hM : ∀ x y, ‖F x y‖ ≤ M) :
    Continuous fun x ↦ ∫ y, F x y ∂μ := by
  apply continuous_iff_isClosed.2
  intro K hK
  apply closure_subset_iff_isClosed.1
  intro x hx
  let D := (fun x ↦ ∫ y, F x y ∂μ) ⁻¹' K
  obtain ⟨a, ha, halim⟩ :=
    exists_seq_pointwise_of_mem_closure_of_separatelyContinuous F hleft hright (D := D) hx
  have h := tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ (hright (a n)).aestronglyMeasurable) (integrable_const M)
    (fun n ↦ ae_of_all μ (hM (a n))) (ae_of_all μ halim)
  exact hK.mem_of_tendsto h (Eventually.of_forall ha)

end Selection

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.Core -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/









/-!
# The group ideal and the JdLG projection

The identity of the smallest group ideal determines the reversible and almost
weakly stable parts of every continuous linear action of the semigroup. We
also construct the group ideal from uniqueness of the minimal idempotent in
a compact Hausdorff semigroup with continuous right translations.
-/

section

namespace Mixing.JdLGBridge

/-- A two-sided ideal of a semigroup that is a group for the inherited multiplication. -/
structure GroupIdeal (S : Type*) [Semigroup S] where
  carrier : Set S
  identity : S
  identity_mem : identity ∈ carrier
  mul_mem_left : ∀ a : S, ∀ {b : S}, b ∈ carrier → a * b ∈ carrier
  mul_mem_right : ∀ {a : S}, a ∈ carrier → ∀ b : S, a * b ∈ carrier
  identity_mul : ∀ {a : S}, a ∈ carrier → identity * a = a
  mul_identity : ∀ {a : S}, a ∈ carrier → a * identity = a
  inverse_exists : ∀ {a : S}, a ∈ carrier →
    ∃ b ∈ carrier, b * a = identity ∧ a * b = identity

namespace GroupIdeal

variable {S : Type*} [Semigroup S] (K : GroupIdeal S)

instance : Nonempty K.carrier := ⟨⟨K.identity, K.identity_mem⟩⟩

noncomputable instance : Group K.carrier where
  mul a b := ⟨a.1 * b.1, K.mul_mem_right a.2 b.1⟩
  one := ⟨K.identity, K.identity_mem⟩
  inv a := ⟨(K.inverse_exists a.2).choose, (K.inverse_exists a.2).choose_spec.1⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (K.identity_mul a.2)
  mul_one a := Subtype.ext (K.mul_identity a.2)
  inv_mul_cancel a := Subtype.ext (K.inverse_exists a.2).choose_spec.2.1

@[simp] theorem coe_one : ((1 : K.carrier) : S) = K.identity := rfl

@[simp] theorem coe_mul (a b : K.carrier) : ((a * b : K.carrier) : S) = a.1 * b.1 := rfl

/-- The identity of the group ideal is an idempotent of the ambient semigroup. -/
theorem identity_idempotent : K.identity * K.identity = K.identity :=
  K.identity_mul K.identity_mem

/-- The identity of the group ideal commutes with every ambient element. -/
theorem identity_mul_eq_mul_identity (s : S) : K.identity * s = s * K.identity := by
  calc
    K.identity * s = (K.identity * s) * K.identity :=
      (K.mul_identity (K.mul_mem_right K.identity_mem s)).symm
    _ = K.identity * (s * K.identity) := mul_assoc _ _ _
    _ = s * K.identity := K.identity_mul (K.mul_mem_left s K.identity_mem)

/-- A group has just one idempotent. -/
theorem eq_identity_of_idempotent {a : S} (ha : a ∈ K.carrier) (haa : a * a = a) :
    a = K.identity := by
  obtain ⟨b, hb, hba, _⟩ := K.inverse_exists ha
  calc
    a = K.identity * a := (K.identity_mul ha).symm
    _ = (b * a) * a := by rw [hba]
    _ = b * a := by rw [mul_assoc, haa]
    _ = K.identity := hba

/-- A group ideal is contained in every nonempty two-sided ideal. -/
theorem subset_of_ideal {I : Set S} (hI : I.Nonempty)
    (hleft : ∀ s : S, ∀ {a : S}, a ∈ I → s * a ∈ I)
    (hright : ∀ {a : S}, a ∈ I → ∀ s : S, a * s ∈ I) : K.carrier ⊆ I := by
  obtain ⟨a, ha⟩ := hI
  obtain ⟨b, hb, hba, _⟩ := K.inverse_exists (K.mul_mem_left a K.identity_mem)
  have hidentity : K.identity ∈ I := hba ▸ hleft b (hright ha K.identity)
  intro x hx
  exact K.identity_mul hx ▸ hright hidentity x

/-- Projection onto the group ideal by multiplication by its identity. -/
noncomputable def groupRetraction : S →ₙ* K.carrier where
  toFun s := ⟨K.identity * s, K.mul_mem_right K.identity_mem s⟩
  map_mul' a b := Subtype.ext <| by
    change K.identity * (a * b) = (K.identity * a) * (K.identity * b)
    rw [← mul_assoc, ← mul_assoc (K.identity * a),
      K.mul_identity (K.mul_mem_right K.identity_mem a)]

theorem groupRetraction_surjective : Function.Surjective K.groupRetraction := fun a =>
  ⟨a.1, Subtype.ext (K.identity_mul a.2)⟩

/-- A surjective semigroup homomorphism sends a group ideal to a group ideal. -/
def map {T : Type*} [Semigroup T] (φ : S →ₙ* T) (hφ : Function.Surjective φ) : GroupIdeal T where
  carrier := φ '' K.carrier
  identity := φ K.identity
  identity_mem := ⟨K.identity, K.identity_mem, rfl⟩
  mul_mem_left := by
    rintro t _ ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := hφ t
    exact ⟨a * b, K.mul_mem_left a hb, φ.map_mul a b⟩
  mul_mem_right := by
    rintro _ ⟨a, ha, rfl⟩ t
    obtain ⟨b, rfl⟩ := hφ t
    exact ⟨a * b, K.mul_mem_right ha b, φ.map_mul a b⟩
  identity_mul := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← map_mul, K.identity_mul ha]
  mul_identity := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← map_mul, K.mul_identity ha]
  inverse_exists := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hba, hab⟩ := K.inverse_exists ha
    exact ⟨φ b, ⟨b, hb, rfl⟩,
      by rw [← map_mul, hba], by rw [← map_mul, hab]⟩

end GroupIdeal

/-- Minimality in the usual order on idempotents, `f ≤ e` when `fe = ef = f`. -/
def IsMinimalIdempotent {S : Type*} [Semigroup S] (e : S) : Prop :=
  e * e = e ∧ ∀ f : S, f * f = f → f * e = f → e * f = f → f = e

theorem GroupIdeal.isMinimalIdempotent_identity {S : Type*} [Semigroup S] (K : GroupIdeal S) :
    IsMinimalIdempotent K.identity := by
  refine ⟨K.identity_idempotent, fun f hff hfe _ => ?_⟩
  apply K.eq_identity_of_idempotent _ hff
  exact hfe ▸ K.mul_mem_left f K.identity_mem

theorem GroupIdeal.eq_identity_of_isMinimalIdempotent {S : Type*} [Semigroup S]
    (K : GroupIdeal S) {f : S} (hf : IsMinimalIdempotent f) : f = K.identity := by
  have hff : (K.identity * f) * (K.identity * f) = K.identity * f := by
    have h := congrArg (fun a : K.carrier => (a : S)) (K.groupRetraction.map_mul f f)
    exact h.symm.trans (congrArg (K.identity * ·) hf.1)
  have hid : K.identity * f = K.identity :=
    K.eq_identity_of_idempotent (K.mul_mem_right K.identity_mem f) hff
  exact (hf.2 K.identity K.identity_idempotent hid
    ((K.identity_mul_eq_mul_identity f).symm.trans hid)).symm

section CompactSemigroup

variable {S : Type*} [Semigroup S]

/-- A subset stable under multiplication on the left by every ambient element. -/
def LeftIdeal (L : Set S) : Prop :=
  ∀ a : S, ∀ ⦃b : S⦄, b ∈ L → a * b ∈ L

/-- A nonempty left ideal that is minimal among nonempty left ideals. -/
def MinimalLeftIdeal (L : Set S) : Prop :=
  L.Nonempty ∧ LeftIdeal L ∧
    ∀ V : Set S, V.Nonempty → LeftIdeal V → V ⊆ L → V = L

theorem principal_leftIdeal (x : S) : LeftIdeal (Set.range (· * x)) := by
  intro a b hb
  obtain ⟨c, rfl⟩ := hb
  exact ⟨a * c, mul_assoc a c x⟩

theorem principal_eq_of_minimalLeftIdeal {L : Set S} (hL : MinimalLeftIdeal L)
    {x : S} (hx : x ∈ L) : Set.range (· * x) = L := by
  let : Nonempty S := ⟨x⟩
  apply hL.2.2 _ (Set.range_nonempty _) (principal_leftIdeal x)
  rintro _ ⟨y, rfl⟩
  exact hL.2.1 y hx

theorem minimalLeftIdeal_image {L : Set S} (hL : MinimalLeftIdeal L) (s : S) :
    MinimalLeftIdeal ((· * s) '' L) := by
  refine ⟨hL.1.image _, ?_, ?_⟩
  · intro a b hb
    obtain ⟨c, hc, rfl⟩ := hb
    exact ⟨a * c, hL.2.1 a hc, mul_assoc a c s⟩
  · intro V hV hVleft hVL
    let U : Set S := {x ∈ L | x * s ∈ V}
    have hU : U.Nonempty := by
      obtain ⟨v, hv⟩ := hV
      obtain ⟨x, hx, rfl⟩ := hVL hv
      exact ⟨x, hx, hv⟩
    have hUleft : LeftIdeal U := by
      intro a y hy
      exact ⟨hL.2.1 a hy.1, (mul_assoc a y s).symm ▸ hVleft a hy.2⟩
    have hUL : U = L := hL.2.2 U hU hUleft fun _ h => h.1
    refine le_antisymm hVL ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ U := hUL.symm ▸ hx
    exact hxU.2

theorem exists_compact_minimalLeftIdeal [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [Nonempty S]
    (hcont : ∀ s : S, Continuous (· * s)) :
    ∃ L : Set S, IsCompact L ∧ MinimalLeftIdeal L := by
  let P : Set (Set S) := {L | IsClosed L ∧ L.Nonempty ∧ LeftIdeal L}
  have hmin : ∃ L, Minimal (· ∈ P) L := by
    refine zorn_superset _ fun C hCP hC => ?_
    refine ⟨⋂₀ C, ⟨isClosed_sInter fun L hL => (hCP hL).1, ?_, ?_⟩,
      fun L hL => Set.sInter_subset_of_mem hL⟩
    · obtain rfl | hCnonempty := C.eq_empty_or_nonempty
      · rw [Set.sInter_empty]
        exact Set.univ_nonempty
      convert
        @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ _ _ hCnonempty.coe_sort
          ((↑) : C → Set S) ?_ ?_ ?_ ?_
      · exact Set.sInter_eq_iInter
      · exact DirectedOn.directed_val (IsChain.directedOn hC.symm)
      · exact fun L => (hCP L.2).2.1
      · exact fun L => (hCP L.2).1.isCompact
      · exact fun L => (hCP L.2).1
    · exact fun a _ hb => Set.mem_sInter.mpr fun L hL =>
        (hCP hL).2.2 a (Set.mem_sInter.mp hb L hL)
  obtain ⟨L, hL⟩ := hmin
  refine ⟨L, hL.prop.1.isCompact, hL.prop.2.1, hL.prop.2.2, ?_⟩
  intro V hV hVleft hVL
  obtain ⟨v, hv⟩ := hV
  have hsubset : Set.range (· * v) ⊆ V := by
    rintro _ ⟨w, rfl⟩
    exact hVleft w hv
  have hEq : Set.range (· * v) = L := hL.eq_of_subset
    ⟨(isCompact_range (hcont v)).isClosed, Set.range_nonempty _, principal_leftIdeal v⟩
    (hsubset.trans hVL)
  exact le_antisymm hVL (hEq ▸ hsubset)

theorem isMinimalIdempotent_of_mem_minimalLeftIdeal {L : Set S}
    (hL : MinimalLeftIdeal L) {e : S} (he : e ∈ L) (heid : e * e = e) :
    IsMinimalIdempotent e := by
  refine ⟨heid, fun f hff hfe hef => ?_⟩
  have hf : f ∈ L := hfe ▸ hL.2.1 f he
  have he' : e ∈ Set.range (· * f) := (principal_eq_of_minimalLeftIdeal hL hf).symm ▸ he
  obtain ⟨a, ha⟩ := he'
  change a * f = e at ha
  calc
    f = e * f := hef.symm
    _ = (a * f) * f := by rw [ha]
    _ = a * f := by rw [mul_assoc, hff]
    _ = e := ha

variable [TopologicalSpace S] [T2Space S]

private theorem unique_idempotent_mem_minimalLeftIdeal {e : S}
    (hcont : ∀ s : S, Continuous (· * s))
    (heUnique : ∀ f : S, IsMinimalIdempotent f → f = e)
    {L : Set S} (hcompact : IsCompact L) (hL : MinimalLeftIdeal L) : e ∈ L := by
  obtain ⟨f, hf, hff⟩ := exists_idempotent_in_compact_subsemigroup hcont L hL.1 hcompact
    (fun a _ _ hb => hL.2.1 a hb)
  exact heUnique f (isMinimalIdempotent_of_mem_minimalLeftIdeal hL hf hff) ▸ hf

variable [CompactSpace S]

/-- In a compact Hausdorff semigroup with continuous right translations,
uniqueness of the minimal idempotent gives a compact group ideal. -/
theorem exists_compact_groupIdeal_of_existsUnique_minimalIdempotent
    (hcont : ∀ s : S, Continuous (· * s)) (h : ∃! e : S, IsMinimalIdempotent e) :
    ∃ K : GroupIdeal S, IsCompact K.carrier := by
  obtain ⟨e, he, heUnique⟩ := h
  let : Nonempty S := ⟨e⟩
  obtain ⟨L, hcompact, hL⟩ := exists_compact_minimalLeftIdeal hcont
  have heL := unique_idempotent_mem_minimalLeftIdeal hcont heUnique hcompact hL
  have hprincipal := principal_eq_of_minimalLeftIdeal hL heL
  have image_eq (s : S) : (· * s) '' L = L := by
    have hmin := minimalLeftIdeal_image hL s
    have he' := unique_idempotent_mem_minimalLeftIdeal hcont heUnique
      (hcompact.image (hcont s)) hmin
    exact (principal_eq_of_minimalLeftIdeal hmin he').symm.trans hprincipal
  have hrightId {a : S} (ha : a ∈ L) : a * e = a := by
    have ha' : a ∈ Set.range (· * e) := hprincipal.symm ▸ ha
    obtain ⟨x, rfl⟩ := ha'
    rw [mul_assoc, he.1]
  have inv_pair {a : S} (ha : a ∈ L) : ∃ b ∈ L, b * a = e ∧ a * b = e := by
    have he' : e ∈ (· * a) '' L := (image_eq a).symm ▸ heL
    obtain ⟨b, hb, hba⟩ := he'
    change b * a = e at hba
    refine ⟨b, hb, hba, heUnique _ (isMinimalIdempotent_of_mem_minimalLeftIdeal hL
      (hL.2.1 a hb) ?_)⟩
    rw [mul_assoc, ← mul_assoc b a b, hba, ← mul_assoc, hrightId ha]
  refine ⟨⟨L, e, heL, hL.2.1, ?_, ?_, @hrightId, @inv_pair⟩, hcompact⟩
  · intro a ha s
    exact image_eq s ▸ (show a * s ∈ (· * s) '' L from ⟨a, ha, rfl⟩)
  · intro a ha
    obtain ⟨b, _, hba, hab⟩ := inv_pair ha
    rw [← hab, mul_assoc, hba, hrightId ha]

/-- The minimal-idempotent criterion for a compact group ideal. -/
theorem exists_compact_groupIdeal_iff_existsUnique_minimalIdempotent
    (hcont : ∀ s : S, Continuous (· * s)) :
    (∃ K : GroupIdeal S, IsCompact K.carrier) ↔ ∃! e : S, IsMinimalIdempotent e := by
  refine ⟨?_, exists_compact_groupIdeal_of_existsUnique_minimalIdempotent hcont⟩
  rintro ⟨K, _⟩
  exact ⟨K.identity, K.isMinimalIdempotent_identity,
    fun _ h => K.eq_identity_of_isMinimalIdempotent h⟩

/-- A nonempty compact commutative semigroup has a unique minimal idempotent. -/
theorem existsUnique_minimalIdempotent_of_commutative [Nonempty S]
    (hcont : ∀ s : S, Continuous (· * s)) (hcomm : ∀ a b : S, a * b = b * a) :
    ∃! e : S, IsMinimalIdempotent e := by
  obtain ⟨L, hcompact, hL⟩ := exists_compact_minimalLeftIdeal hcont
  obtain ⟨e, he, hee⟩ := exists_idempotent_in_compact_subsemigroup hcont L hL.1 hcompact
    (fun a _ _ hb => hL.2.1 a hb)
  have hmin := isMinimalIdempotent_of_mem_minimalLeftIdeal hL he hee
  refine ⟨e, hmin, fun f hf => ?_⟩
  have hfe : (f * e) * e = f * e := by rw [mul_assoc, hee]
  have hef : (f * e) * f = f * e := by
    rw [mul_assoc, hcomm e f, ← mul_assoc, hf.1]
  have hff : (f * e) * (f * e) = f * e := by rw [← mul_assoc, hef, hfe]
  have hEqE := hmin.2 (f * e) hff hfe ((hcomm e (f * e)).trans hfe)
  have hEqF := hf.2 (f * e) hff hef ((hcomm f (f * e)).trans hef)
  exact hEqF.symm.trans hEqE

end CompactSemigroup

section Operators

variable {S 𝕜 E : Type*} [Semigroup S] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Equation (1), expressed for the semigroup acting by bounded operators. -/
def IsReversible (ρ : S →ₙ* (E →L[𝕜] E)) (x : E) : Prop :=
  ∀ a : S, ∃ b : S, ρ b (ρ a x) = x

/-- Equation (1)'s almost weakly stable part, expressed using the operator closure. -/
def IsAlmostWeaklyStable (ρ : S →ₙ* (E →L[𝕜] E)) (x : E) : Prop :=
  ∃ a : S, ρ a x = 0

variable (K : GroupIdeal S) (ρ : S →ₙ* (E →L[𝕜] E))

/-- The JdLG projection is the action of the group-ideal identity. -/
def GroupIdeal.projection : E →L[𝕜] E := ρ K.identity

theorem GroupIdeal.projection_apply_apply (x : E) : K.projection ρ (K.projection ρ x) =
    K.projection ρ x := by
  change (ρ K.identity * ρ K.identity) x = ρ K.identity x
  rw [← map_mul, K.identity_idempotent]

theorem GroupIdeal.projection_commutes (s : S) (x : E) :
    K.projection ρ (ρ s x) = ρ s (K.projection ρ x) := by
  change (ρ K.identity * ρ s) x = (ρ s * ρ K.identity) x
  rw [← map_mul, ← map_mul, K.identity_mul_eq_mul_identity]

theorem GroupIdeal.reversible_iff_fixed (x : E) :
    IsReversible ρ x ↔ K.projection ρ x = x := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h K.identity
    calc
      K.projection ρ x = K.projection ρ (ρ b (K.projection ρ x)) :=
        congrArg (K.projection ρ) hb.symm
      _ = ρ b (K.projection ρ (K.projection ρ x)) := K.projection_commutes ρ b _
      _ = x := by rw [K.projection_apply_apply]; exact hb
  · intro hx a
    obtain ⟨b, hb, hba, _⟩ := K.inverse_exists (K.mul_mem_right K.identity_mem a)
    refine ⟨b, ?_⟩
    change (ρ b * ρ a) x = x
    have hb' : b * a = K.identity := by rwa [← mul_assoc, K.mul_identity hb] at hba
    rw [← map_mul, hb']
    exact hx

theorem GroupIdeal.stable_iff_projection_eq_zero (x : E) :
    IsAlmostWeaklyStable ρ x ↔ K.projection ρ x = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, _, hba, _⟩ := K.inverse_exists (K.mul_mem_right K.identity_mem a)
    change ρ K.identity x = 0
    rw [← hba, map_mul, map_mul]
    change ρ b (ρ K.identity (ρ a x)) = 0
    simp [ha]
  · exact fun h => ⟨K.identity, h⟩

theorem GroupIdeal.projection_isIdempotentElem :
    IsIdempotentElem (K.projection ρ).toLinearMap := by
  change (K.projection ρ).toLinearMap * (K.projection ρ).toLinearMap =
    (K.projection ρ).toLinearMap
  ext x
  exact K.projection_apply_apply ρ x

/-- The reversible part is the image of the projection. -/
theorem GroupIdeal.reversible_iff_mem_range (x : E) :
    IsReversible ρ x ↔ x ∈ LinearMap.range (K.projection ρ).toLinearMap := by
  exact (K.reversible_iff_fixed ρ x).trans
    (LinearMap.IsIdempotentElem.mem_range_iff (K.projection_isIdempotentElem ρ)).symm

/-- The almost weakly stable part is the kernel of the projection. -/
theorem GroupIdeal.stable_iff_mem_ker (x : E) :
    IsAlmostWeaklyStable ρ x ↔ x ∈ LinearMap.ker (K.projection ρ).toLinearMap :=
  (K.stable_iff_projection_eq_zero ρ x).trans LinearMap.mem_ker.symm

/-- The reversible range and the almost weakly stable kernel are complementary. -/
theorem GroupIdeal.range_isCompl_ker :
    IsCompl (LinearMap.range (K.projection ρ).toLinearMap)
      (LinearMap.ker (K.projection ρ).toLinearMap) :=
  LinearMap.IsIdempotentElem.isCompl (K.projection_isIdempotentElem ρ)

/-- The reversible range is a closed subspace of the Banach space. -/
theorem GroupIdeal.isClosed_range_projection :
    IsClosed (LinearMap.range (K.projection ρ).toLinearMap : Set E) := by
  have hEq : (LinearMap.range (K.projection ρ).toLinearMap : Set E) =
      {x | K.projection ρ x = x} := by
    ext x
    exact LinearMap.IsIdempotentElem.mem_range_iff (K.projection_isIdempotentElem ρ)
  rw [hEq]
  exact isClosed_eq (K.projection ρ).continuous continuous_id

/-- The stable kernel is a closed subspace of the Banach space. -/
theorem GroupIdeal.isClosed_ker_projection :
    IsClosed (LinearMap.ker (K.projection ρ).toLinearMap : Set E) := by
  change IsClosed {x | K.projection ρ x = 0}
  exact isClosed_eq (K.projection ρ).continuous continuous_const

/-- The projection and its complementary projection give the two components of a vector. -/
theorem GroupIdeal.projection_splitting (x : E) :
    IsReversible ρ (K.projection ρ x) ∧
    IsAlmostWeaklyStable ρ (x - K.projection ρ x) ∧
    x = K.projection ρ x + (x - K.projection ρ x) := by
  refine ⟨(K.reversible_iff_fixed ρ _).mpr (K.projection_apply_apply ρ x), ?_, ?_⟩
  · apply (K.stable_iff_projection_eq_zero ρ _).mpr
    rw [map_sub, K.projection_apply_apply, sub_self]
  · rw [add_comm, sub_add_cancel]

/-- The projection intertwines under a quotient homomorphism on the acting semigroups. -/
theorem GroupIdeal.projection_intertwines {T F : Type*} [Semigroup T] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (φ : S →ₙ* T) (hφ : Function.Surjective φ)
    (τ : T →ₙ* (F →L[𝕜] F)) (f : E →L[𝕜] F)
    (hf : ∀ s x, τ (φ s) (f x) = f (ρ s x)) (x : E) :
    (K.map φ hφ).projection τ (f x) = f (K.projection ρ x) := hf K.identity x

/-- The range and kernel identities of Theorem 2.3(ii), given the induced surjective homomorphism
on the acting semigroups. -/
theorem GroupIdeal.projection_range_kernel_map {T F : Type*} [Semigroup T]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (φ : S →ₙ* T) (hφ : Function.Surjective φ)
    (τ : T →ₙ* (F →L[𝕜] F)) (f : E →L[𝕜] F) (hfSurj : Function.Surjective f)
    (hf : ∀ s x, τ (φ s) (f x) = f (ρ s x)) :
    (LinearMap.range (K.projection ρ).toLinearMap).map f.toLinearMap =
        LinearMap.range ((K.map φ hφ).projection τ).toLinearMap ∧
      (LinearMap.ker (K.projection ρ).toLinearMap).map f.toLinearMap =
        LinearMap.ker ((K.map φ hφ).projection τ).toLinearMap := by
  have hP := K.projection_intertwines ρ φ hφ τ f hf
  constructor
  · ext z
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨f y, hP y⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hfSurj y
      exact ⟨K.projection ρ x, ⟨x, rfl⟩, (hP x).symm⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (K.map φ hφ).projection τ (f x) = 0
      rw [hP, show K.projection ρ x = 0 from hx, map_zero]
    · intro hz
      obtain ⟨x, rfl⟩ := hfSurj z
      refine ⟨x - K.projection ρ x, ?_, ?_⟩
      · change K.projection ρ (x - K.projection ρ x) = 0
        rw [map_sub, K.projection_apply_apply, sub_self]
      · change f (x - K.projection ρ x) = f x
        rw [map_sub, ← hP, show (K.map φ hφ).projection τ (f x) = 0 from hz, sub_zero]

end Operators

section WeakOperator

variable {S 𝕜 E : Type*} [Semigroup S] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The given representation viewed in the weak operator topology. -/
def weakRepresentation (π : S →ₙ* (E →L[𝕜] E)) : S →ₙ* (E →WOT[𝕜] E) :=
  ContinuousLinearMapWOT.ringEquiv.symm.toMulHom.comp π

/-- The weak operator closure of the represented semigroup. -/
def weakOperatorClosure (π : S →ₙ* (E →L[𝕜] E)) : Subsemigroup (E →WOT[𝕜] E) :=
  (weakRepresentation π).srange.topologicalClosure

/-- The action of the operator closure, returning ordinary continuous linear maps. -/
def closureAction (π : S →ₙ* (E →L[𝕜] E)) : (weakOperatorClosure π) →ₙ* (E →L[𝕜] E) :=
  ContinuousLinearMapWOT.ringEquiv.toMulHom.comp (MulMemClass.subtype (weakOperatorClosure π))

/-- The original semigroup maps into its weak operator closure with dense image. -/
def closureInclusion (π : S →ₙ* (E →L[𝕜] E)) : S →ₙ* weakOperatorClosure π :=
  (weakRepresentation π).codRestrict (weakOperatorClosure π) fun s => subset_closure ⟨s, rfl⟩

@[simp] theorem closureAction_inclusion (π : S →ₙ* (E →L[𝕜] E)) (s : S) :
    closureAction π (closureInclusion π s) = π s := rfl

theorem denseRange_closureInclusion (π : S →ₙ* (E →L[𝕜] E)) :
    DenseRange (closureInclusion π) := by
  intro a
  rw [closure_subtype, ← Set.range_comp]
  exact a.2

/-- The paper's JdLG-admissibility condition on the weak operator closure. -/
def IsJdLGAdmissible (π : S →ₙ* (E →L[𝕜] E)) : Prop :=
  IsCompact (weakOperatorClosure π : Set (E →WOT[𝕜] E)) ∧
    ∃! e : weakOperatorClosure π, IsMinimalIdempotent e

variable [SeparatingDual 𝕜 E]

/-- The weak operator closure of an admissible representation has a compact group ideal. -/
theorem exists_groupIdeal_of_admissible {π : S →ₙ* (E →L[𝕜] E)} (hπ : IsJdLGAdmissible π) :
    ∃ K : GroupIdeal (weakOperatorClosure π), IsCompact K.carrier := by
  let : CompactSpace (weakOperatorClosure π) := isCompact_iff_compactSpace.mp hπ.1
  exact exists_compact_groupIdeal_of_existsUnique_minimalIdempotent
    continuous_mul_const hπ.2

/-- Almost weak stability means that zero belongs to the weak closure of the original orbit. -/
theorem stable_iff_zero_mem_weakOrbitClosure {π : S →ₙ* (E →L[𝕜] E)}
    (hcompact : IsCompact (weakOperatorClosure π : Set (E →WOT[𝕜] E))) (x : E) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      (0 : WeakSpace 𝕜 E) ∈ closure (Set.range fun s : S => toWeakSpace 𝕜 E (π s x)) := by
  let evaluation : (E →WOT[𝕜] E) → WeakSpace 𝕜 E := fun a => toWeakSpace 𝕜 E (a x)
  have hEval : Continuous evaluation := WeakBilin.continuous_of_continuous_eval _
    fun y => ContinuousLinearMapWOT.continuous_dual_apply x y
  have hImage : evaluation '' (weakOperatorClosure π : Set (E →WOT[𝕜] E)) =
      closure (Set.range fun s : S => toWeakSpace 𝕜 E (π s x)) := by
    apply le_antisymm
    · have hEvalRange : evaluation '' Set.range (weakRepresentation π) =
          Set.range (fun s : S => toWeakSpace 𝕜 E (π s x)) := by
        rw [← Set.range_comp]
        rfl
      change evaluation '' closure (Set.range (weakRepresentation π)) ⊆ _
      rw [← hEvalRange]
      exact image_closure_subset_closure_image hEval
    · apply closure_minimal _ (hcompact.image hEval).isClosed
      rintro _ ⟨s, rfl⟩
      exact ⟨weakRepresentation π s, (closureInclusion π s).2, rfl⟩
  rw [← hImage]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.1, a.2, (congrArg (toWeakSpace 𝕜 E) ha).trans (map_zero _)⟩
  · rintro ⟨a, ha, hz⟩
    exact ⟨⟨a, ha⟩, (toWeakSpace 𝕜 E).injective (hz.trans (map_zero _).symm)⟩

/-- The commutative case of Theorem 1.2(i). Weak compactness of the operator closure suffices. -/
theorem admissible_of_commutative [Nonempty S] {π : S →ₙ* (E →L[𝕜] E)}
    (hcompact : IsCompact (weakOperatorClosure π : Set (E →WOT[𝕜] E)))
    (hcomm : ∀ a b : S, π a * π b = π b * π a) : IsJdLGAdmissible π := by
  let : CompactSpace (weakOperatorClosure π) := isCompact_iff_compactSpace.mp hcompact
  let : Nonempty (weakOperatorClosure π) := ⟨⟨weakRepresentation π (Classical.arbitrary S),
    subset_closure ⟨Classical.arbitrary S, rfl⟩⟩⟩
  have : IsMulCommutative (weakRepresentation π).srange := by
    apply IsMulCommutative.of_setLike_mul_comm
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    apply ContinuousLinearMapWOT.ringEquiv.injective
    rw [map_mul, map_mul]
    exact hcomm a b
  let : IsMulCommutative (weakOperatorClosure π) := inferInstanceAs
    (IsMulCommutative (weakRepresentation π).srange.topologicalClosure)
  exact ⟨hcompact, existsUnique_minimalIdempotent_of_commutative continuous_mul_const
    (fun a b => mul_comm' a b)⟩

/-- The JdLG decomposition for a relatively weakly compact, admissible representation.
The projection belongs to the weak operator closure, commutes with that closure,
and identifies the two spaces of equation (1) as its range and kernel. -/
theorem decomposition_of_admissible {π : S →ₙ* (E →L[𝕜] E)} (hπ : IsJdLGAdmissible π) :
    ∃ e : weakOperatorClosure π,
      IsMinimalIdempotent e ∧
      (∀ a : weakOperatorClosure π, e * a = a * e) ∧
      IsCompl (LinearMap.range (closureAction π e).toLinearMap)
        (LinearMap.ker (closureAction π e).toLinearMap) ∧
      (∀ x : E, IsReversible (closureAction π) x ↔
        x ∈ LinearMap.range (closureAction π e).toLinearMap) ∧
      ∀ x : E, IsAlmostWeaklyStable (closureAction π) x ↔
        x ∈ LinearMap.ker (closureAction π e).toLinearMap := by
  obtain ⟨K, _⟩ := exists_groupIdeal_of_admissible hπ
  exact ⟨K.identity, K.isMinimalIdempotent_identity, K.identity_mul_eq_mul_identity,
    K.range_isCompl_ker _, K.reversible_iff_mem_range _, K.stable_iff_mem_ker _⟩


end WeakOperator

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.Stable -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/







/-!
# Haar coefficients on the almost weakly stable part

Lemma 4.1 of Barthmann, Farhangi and Kuznetsova, arXiv:2509.24003v3, uses the
compact group ideal of the weakly almost periodic compactification. This file
proves the coefficient criterion on a compact group ideal using normalized Haar
measure and continuous matrix coefficients.
-/

section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators

namespace Mixing.JdLGBridge

section CompactGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Haar measure normalized to give the whole compact group mass one. -/
noncomputable def normalizedHaar : Measure G :=
  Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

instance : (normalizedHaar G).IsHaarMeasure := by
  unfold normalizedHaar
  infer_instance

instance : IsProbabilityMeasure (normalizedHaar G) where
  measure_univ := by
    unfold normalizedHaar
    exact Measure.haarMeasure_self

end CompactGroup

section InvariantMeasure

variable {S G : Type*} [Semigroup S] [TopologicalSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S]
  [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The retraction onto the compact group ideal transports every left-invariant probability
to a full-support left-invariant probability on the group. Joint continuity of multiplication
is unnecessary for this transfer. -/
theorem exists_fullSupportProbability_groupIdeal (i : G →ₙ* S) (hi : Continuous i)
    (hinjective : Function.Injective i) (hleft : ∀ s : S, Continuous (fun t => s * t))
    (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s) (μ : Measure S)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    ∃ ν : Measure G, IsProbabilityMeasure ν ∧ Measure.IsMulLeftInvariant ν ∧
      ν.IsOpenPosMeasure ∧ μ = ν.map i := by
  have hembedding := (hi.isClosedEmbedding hinjective).isEmbedding
  let p : S → G := fun s => (habsorb s).choose
  have hpi (s : S) : i (p s) = i 1 * s := (habsorb s).choose_spec
  have hp : Continuous p := by
    apply hembedding.continuous_iff.mpr
    rw [show i ∘ p = fun s => i 1 * s from funext hpi]
    exact hleft (i 1)
  have hgleft (g : G) : Continuous (fun t : G => g * t) := by
    apply hembedding.continuous_iff.mpr
    change Continuous (fun t : G => i (g * t))
    simpa only [map_mul, Function.comp_def] using (hleft (i g)).comp hi
  let ν : Measure G := μ.map p
  have hνprobability : IsProbabilityMeasure ν := by
    unfold ν
    infer_instance
  have hνinvariant : Measure.IsMulLeftInvariant ν := ⟨fun g => by
    have heq : (g * ·) ∘ p = p ∘ (i g * ·) := by
      funext s
      apply hinjective
      change i (g * p s) = i (p (i g * s))
      rw [map_mul, hpi, hpi, ← mul_assoc, ← map_mul, mul_one, ← mul_assoc, ← map_mul, one_mul]
    unfold ν
    rw [Measure.map_map (hgleft g).measurable hp.measurable, heq,
      ← Measure.map_map hp.measurable (hleft (i g)).measurable,
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
  have hνfullSupport : ν.IsOpenPosMeasure := by
    constructor
    intro U hU hnonempty hzero
    obtain ⟨u, hu⟩ := hnonempty
    let cover : G → Set G := fun g => (g * ·) ⁻¹' U
    have hcover : (univ : Set G) ⊆ ⋃ g, cover g := by
      intro t _
      apply mem_iUnion.mpr
      exact ⟨u * t⁻¹, by simpa [cover, mul_assoc] using hu⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover cover
      (fun g => hU.preimage (hgleft g)) hcover
    have hnull (g : G) : ν (cover g) = 0 := by
      rw [show ν (cover g) = (ν.map (g * ·)) U from
        (Measure.map_apply (hgleft g).measurable hU.measurableSet).symm,
        hνinvariant.map_mul_left_eq_self g, hzero]
    have hle : ν univ ≤ 0 := calc
      ν univ ≤ ν (⋃ g ∈ F, cover g) := measure_mono hF
      _ ≤ ∑ g ∈ F, ν (cover g) := measure_biUnion_finset_le _ _
      _ = 0 := by simp only [hnull, Finset.sum_const_zero]
    simp [hνprobability.measure_univ] at hle
  refine ⟨ν, hνprobability, hνinvariant, hνfullSupport, ?_⟩
  unfold ν
  rw [Measure.map_map hi.measurable hp.measurable,
    show i ∘ p = (i 1 * ·) from funext hpi, Measure.IsMulLeftInvariant.map_mul_left_eq_self]

/-- If the compact ideal is a topological group, an invariant probability is the pushforward
of its normalized Haar measure. -/
theorem leftInvariantProbability_eq_groupIdealHaar [IsTopologicalGroup G]
    (i : G →ₙ* S) (hi : Continuous i) (hinjective : Function.Injective i)
    (hleft : ∀ s : S, Continuous (fun t => s * t)) (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s)
    (μ : Measure S) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    μ = (normalizedHaar G).map i := by
  obtain ⟨ν, hνprobability, hνinvariant, _, hμ⟩ :=
    exists_fullSupportProbability_groupIdeal i hi hinjective hleft habsorb μ
  have : ν.IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior ν univ isCompact_univ
      (by simp) (by simp) (by simp)
  have hν : ν = normalizedHaar G := Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν _
  rwa [← hν]

end InvariantMeasure

section Annihilator

variable {S G E : Type*} [Semigroup S] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A vector killed by one semigroup element is killed by the identity of the group ideal.
The range condition is the absorption used in this implication. -/
theorem exists_annihilator_iff_group_identity (i : G →ₙ* S) (ρ : S →ₙ* (E →L[ℂ] E))
    (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s) (x : E) :
    (∃ s : S, ρ s x = 0) ↔ ρ (i 1) x = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨g, hg⟩ := habsorb s
    have hzero : ρ (i g) x = 0 := by
      rw [hg, map_mul]
      change ρ (i 1) (ρ s x) = 0
      rw [hs, map_zero]
    have heq : ρ (i (g⁻¹ * g)) x = ρ (i g⁻¹) (ρ (i g) x) := by
      simp only [map_mul]; rfl
    rw [inv_mul_cancel, hzero, map_zero] at heq
    exact heq
  · intro hx
    exact ⟨i 1, hx⟩

end Annihilator

section Coefficients

variable {S G E : Type*} [Semigroup S] [Group G] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Haar integral of a power of the norm of a scalar coefficient. -/
noncomputable def haarCoefficientMoment [IsTopologicalGroup G]
    (i : G →ₙ* S) (ρ : S →ₙ* (E →L[ℂ] E))
    (x : E) (f : StrongDual ℂ E) (p : ℝ) : ℝ :=
  ∫ g, ‖f (ρ (i g) x)‖ ^ p ∂normalizedHaar G

/-- For a weakly continuous orbit on the group ideal, the moment at any positive power for a
full-support measure vanishes exactly when the identity of the group ideal kills the vector. -/
theorem fullSupportCoefficientMoments_eq_zero_iff (i : G →ₙ* S) (ρ : S →ₙ* (E →L[ℂ] E))
    (x : E) (hcontinuous : ∀ f : StrongDual ℂ E, Continuous (fun g => f (ρ (i g) x)))
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    {p : ℝ} (hp : 0 < p) :
    (∀ f : StrongDual ℂ E, (∫ g, ‖f (ρ (i g) x)‖ ^ p ∂ν) = 0) ↔ ρ (i 1) x = 0 := by
  constructor
  · intro h
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
    intro f
    let integrand : G → ℝ := fun g => ‖f (ρ (i g) x)‖ ^ p
    have hcont : Continuous integrand := (hcontinuous f).norm.rpow_const (fun _ => Or.inr hp.le)
    have hnneg : 0 ≤ integrand := fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have haezero := (integral_eq_zero_iff_of_nonneg hnneg
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp (h f)
    have heq := (hcont.ae_eq_iff_eq ν continuous_zero).mp haezero
    have hone : ‖f (ρ (i 1) x)‖ ^ p = 0 := congrFun heq 1
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp.ne').mp hone)
  · intro h f
    have hzero (g : G) : ρ (i g) x = 0 := by
      have heq : ρ (i (g * 1)) x = ρ (i g) (ρ (i 1) x) := by simp only [map_mul]; rfl
      rw [mul_one, h, map_zero] at heq
      exact heq
    simp [hzero, Real.zero_rpow hp.ne']

/-- The equivalence specialized to normalized Haar measure on a compact topological group. -/
theorem haarCoefficientMoments_eq_zero_iff [IsTopologicalGroup G]
    (i : G →ₙ* S) (ρ : S →ₙ* (E →L[ℂ] E))
    (x : E) (hcontinuous : ∀ f : StrongDual ℂ E, Continuous (fun g => f (ρ (i g) x)))
    {p : ℝ} (hp : 0 < p) :
    (∀ f : StrongDual ℂ E, haarCoefficientMoment i ρ x f p = 0) ↔ ρ (i 1) x = 0 :=
  fullSupportCoefficientMoments_eq_zero_iff i ρ x hcontinuous (normalizedHaar G) hp

/-- The three clauses of the Haar coefficient criterion, on the compact group ideal of a
semigroup of operators. In particular, vanishing for one common positive power suffices. -/
theorem almostWeaklyStable_iff_haarCoefficientMoments [IsTopologicalGroup G] (i : G →ₙ* S)
    (ρ : S →ₙ* (E →L[ℂ] E)) (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s)
    (x : E) (hcontinuous : ∀ f : StrongDual ℂ E, Continuous (fun g => f (ρ (i g) x))) :
    ((∃ s : S, ρ s x = 0) ↔ ∀ p : ℝ, 0 < p → ∀ f : StrongDual ℂ E,
        haarCoefficientMoment i ρ x f p = 0) ∧
      ((∃ s : S, ρ s x = 0) ↔ ∃ p : ℝ, 0 < p ∧ ∀ f : StrongDual ℂ E,
        haarCoefficientMoment i ρ x f p = 0) := by
  have hannihilator := exists_annihilator_iff_group_identity i ρ habsorb x
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hx p hp
    exact (haarCoefficientMoments_eq_zero_iff i ρ x hcontinuous hp).2 (hannihilator.1 hx)
  · intro h
    exact hannihilator.2 ((haarCoefficientMoments_eq_zero_iff i ρ x hcontinuous zero_lt_one).1
      (h 1 zero_lt_one))
  · intro hx
    exact ⟨1, zero_lt_one, (haarCoefficientMoments_eq_zero_iff i ρ x hcontinuous zero_lt_one).2
      (hannihilator.1 hx)⟩
  · rintro ⟨p, hp, h⟩
    exact hannihilator.2 ((haarCoefficientMoments_eq_zero_iff i ρ x hcontinuous hp).1 h)

/-- The almost weak stability criterion for any left-invariant probability on the compact
semigroup, expressed through its scalar matrix coefficients. -/
theorem almostWeaklyStable_iff_invariantProbabilityMoments
    [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    (i : G →ₙ* S) (hi : Continuous i) (hinjective : Function.Injective i)
    (hleft : ∀ s : S, Continuous (fun t => s * t)) (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s)
    (ρ : S →ₙ* (E →L[ℂ] E)) (x : E)
    (hcontinuous : ∀ f : StrongDual ℂ E, Continuous (fun s => f (ρ s x)))
    (μ : Measure S) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    ((∃ s : S, ρ s x = 0) ↔ ∀ p : ℝ, 0 < p → ∀ f : StrongDual ℂ E,
        (∫ s, ‖f (ρ s x)‖ ^ p ∂μ) = 0) ∧
      ((∃ s : S, ρ s x = 0) ↔ ∃ p : ℝ, 0 < p ∧ ∀ f : StrongDual ℂ E,
        (∫ s, ‖f (ρ s x)‖ ^ p ∂μ) = 0) := by
  obtain ⟨ν, hνprobability, _, hνsupport, hμ⟩ :=
    exists_fullSupportProbability_groupIdeal i hi hinjective hleft habsorb μ
  have hmoments (p : ℝ) (hp : 0 < p) (f : StrongDual ℂ E) :
      (∫ s, ‖f (ρ s x)‖ ^ p ∂μ) = ∫ g, ‖f (ρ (i g) x)‖ ^ p ∂ν := by
    have hf : Continuous (fun s => ‖f (ρ s x)‖ ^ p) :=
      (hcontinuous f).norm.rpow_const (fun _ => Or.inr hp.le)
    rw [hμ, integral_map hi.measurable.aemeasurable hf.aestronglyMeasurable]
  have hcriterion (p : ℝ) (hp : 0 < p) :
      (∀ f : StrongDual ℂ E, (∫ s, ‖f (ρ s x)‖ ^ p ∂μ) = 0) ↔ ∃ s : S, ρ s x = 0 := by
    simp_rw [hmoments p hp]
    exact (fullSupportCoefficientMoments_eq_zero_iff i ρ x (fun f =>
      (hcontinuous f).comp hi) ν hp).trans
        (exists_annihilator_iff_group_identity i ρ habsorb x).symm
  refine ⟨⟨fun hx p hp => (hcriterion p hp).2 hx, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    exact (hcriterion 1 zero_lt_one).1 (h 1 zero_lt_one)
  · intro hx
    exact ⟨1, zero_lt_one, (hcriterion 1 zero_lt_one).2 hx⟩
  · rintro ⟨p, hp, hf⟩
    exact (hcriterion p hp).1 hf

end Coefficients

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.StableMeans -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-!
# Invariant means on the compact semigroup

The real positive functional of a mean is represented by its regular probability measure.
Translation invariance then identifies the measure with Haar measure on the group ideal.
This proves the compact-host form of Lemma 4.1 of Barthmann, Farhangi and Kuznetsova,
arXiv:2509.24003v3.
-/

section

open MeasureTheory Set
open scoped CompactlySupported

namespace Mixing.JdLGBridge

section Mean

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S]

/-- A continuous real function on a compact space has compact support. -/
def compactRealFunction (f : S → ℝ) (hf : Continuous f) : C_c(S, ℝ) :=
  ⟨⟨f, hf⟩, HasCompactSupport.of_compactSpace _⟩

/-- The real positive functional of a normalized left-invariant mean on a compact semigroup.
We use compactly supported continuous functions, which on this space include all continuous
functions. -/
structure LeftInvariantContinuousMean (hleft : ∀ s : S, Continuous (fun t => s * t)) where
  functional : C_c(S, ℝ) →ₚ[ℝ] ℝ
  normalized : functional (compactRealFunction (fun _ => 1) continuous_const) = 1
  translate : ∀ (s : S) (f : C_c(S, ℝ)),
    functional (compactRealFunction (fun t => f (s * t)) (f.continuous.comp (hleft s))) =
      functional f

namespace LeftInvariantContinuousMean

variable [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {hleft : ∀ s : S, Continuous (fun t => s * t)} (m : LeftInvariantContinuousMean hleft)

instance rieszMeasure_probability : IsProbabilityMeasure (RealRMK.rieszMeasure m.functional) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := (RealRMK.integral_rieszMeasure m.functional
    (compactRealFunction (fun _ : S => 1) continuous_const)).trans m.normalized
  change (∫ _ : S, (1 : ℝ) ∂RealRMK.rieszMeasure m.functional) = 1 at h
  simpa only [integral_const, smul_eq_mul, mul_one] using h

instance rieszMeasure_leftInvariant :
    Measure.IsMulLeftInvariant (RealRMK.rieszMeasure m.functional) := by
  constructor
  intro s
  let μ := RealRMK.rieszMeasure m.functional
  let translation : S → S := fun t => s * t
  have htranslation : Continuous translation := hleft s
  have : IsFiniteMeasure (μ.map translation) := μ.isFiniteMeasure_map translation
  have : (μ.map translation).InnerRegular := Measure.InnerRegular.map_of_continuous htranslation
  change μ.map translation = μ
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : AEStronglyMeasurable (fun t => f t) (μ.map translation) :=
    f.continuous.aestronglyMeasurable
  rw [integral_map htranslation.measurable.aemeasurable hf]
  have h := RealRMK.integral_rieszMeasure m.functional
    (compactRealFunction (fun t => f (s * t)) (f.continuous.comp (hleft s)))
  exact h.trans ((m.translate s f).trans (RealRMK.integral_rieszMeasure m.functional f).symm)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The left-invariant mean integrates the restriction of each continuous function against
normalized Haar measure on the compact group ideal. -/
theorem apply_eq_groupIdealHaar (i : G →ₙ* S) (hi : Continuous i)
    (hinjective : Function.Injective i) (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s)
    (f : C_c(S, ℝ)) :
    m.functional f = ∫ g, f (i g) ∂normalizedHaar G := by
  have hμ := leftInvariantProbability_eq_groupIdealHaar i hi hinjective hleft habsorb
    (RealRMK.rieszMeasure m.functional)
  have hf : AEStronglyMeasurable (fun t => f t) ((normalizedHaar G).map i) :=
    f.continuous.aestronglyMeasurable
  rw [← RealRMK.integral_rieszMeasure, hμ, integral_map hi.measurable.aemeasurable hf]

end LeftInvariantContinuousMean

end Mean

section Stability

variable {S G E : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S]
  [T2Space S] [MeasurableSpace S] [BorelSpace S]
  [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The functional in the compact-host version of (9) applied to a matrix coefficient. -/
noncomputable def compactCoefficientMoment
    {hleft : ∀ s : S, Continuous (fun t => s * t)} (m : LeftInvariantContinuousMean hleft)
    (ρ : S →ₙ* (E →L[ℂ] E)) (x : E) (f : StrongDual ℂ E)
    (hcontinuous : Continuous (fun s => f (ρ s x))) (p : ℝ) (hp : 0 < p) : ℝ :=
  m.functional <| compactRealFunction (fun s => ‖f (ρ s x)‖ ^ p)
    (hcontinuous.norm.rpow_const (fun _ => Or.inr hp.le))

/-- Almost weak stability is equivalent to vanishing of all coefficient moments at any
positive power, and to vanishing at some common positive power. The mean here is the mean
on the compact semigroup, as represented in (11) of the paper. -/
theorem almostWeaklyStable_iff_continuousMeanMoments
    {hleft : ∀ s : S, Continuous (fun t => s * t)} (m : LeftInvariantContinuousMean hleft)
    (i : G →ₙ* S) (hi : Continuous i) (hinjective : Function.Injective i)
    (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s)
    (ρ : S →ₙ* (E →L[ℂ] E)) (x : E)
    (hcontinuous : ∀ f : StrongDual ℂ E, Continuous (fun s => f (ρ s x))) :
    ((∃ s : S, ρ s x = 0) ↔ ∀ (p : ℝ) (hp : 0 < p) (f : StrongDual ℂ E),
        compactCoefficientMoment m ρ x f (hcontinuous f) p hp = 0) ∧
      ((∃ s : S, ρ s x = 0) ↔ ∃ (p : ℝ) (hp : 0 < p), ∀ f : StrongDual ℂ E,
        compactCoefficientMoment m ρ x f (hcontinuous f) p hp = 0) := by
  have hmoment (p : ℝ) (hp : 0 < p) (f : StrongDual ℂ E) :
      compactCoefficientMoment m ρ x f (hcontinuous f) p hp =
        ∫ s, ‖f (ρ s x)‖ ^ p ∂RealRMK.rieszMeasure m.functional :=
    (RealRMK.integral_rieszMeasure m.functional _).symm
  have hcriterion := almostWeaklyStable_iff_invariantProbabilityMoments i hi hinjective
    hleft habsorb ρ x hcontinuous (RealRMK.rieszMeasure m.functional)
  refine ⟨⟨fun hx p hp f => (hmoment p hp f).trans (hcriterion.1.mp hx p hp f), ?_⟩,
    ⟨?_, ?_⟩⟩
  · intro h
    exact hcriterion.1.mpr fun p hp f => (hmoment p hp f).symm.trans (h p hp f)
  · intro hx
    obtain ⟨p, hp, hf⟩ := hcriterion.2.mp hx
    exact ⟨p, hp, fun f => (hmoment p hp f).trans (hf f)⟩
  · rintro ⟨p, hp, hf⟩
    exact hcriterion.2.mpr ⟨p, hp, fun f => (hmoment p hp f).symm.trans (hf f)⟩

end Stability

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.StableReturns -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-!
# Weak return sets of full invariant measure

The weak-neighborhood criterion of Theorem 4.2 on the compact semigroup host,
for an invariant Borel probability measure.
-/

section

open MeasureTheory Set

namespace Mixing.JdLGBridge

/-- A continuous function on a space with a full-support probability measure is constantly
`y` when the preimage of each open neighborhood of `y` has full measure. -/
theorem continuous_eq_const_of_measure_preimage_eq_one {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {f : X → Y} {y : Y} (hf : Continuous f)
    (hfull : ∀ U : Set Y, IsOpen U → y ∈ U → μ (f ⁻¹' U) = 1) :
    ∀ x : X, f x = y := by
  intro x
  by_contra hxy
  obtain ⟨U, V, hU, hV, hyU, hxV, hUV⟩ := t2_separation (Ne.symm hxy)
  have hnull : μ (f ⁻¹' U)ᶜ = 0 := by
    rw [measure_compl (hU.preimage hf).measurableSet (measure_ne_top μ _),
      measure_univ, hfull U hU hyU, tsub_self]
  have hsubset : f ⁻¹' V ⊆ (f ⁻¹' U)ᶜ := fun _ hV' hU' =>
    Set.disjoint_left.mp hUV hU' hV'
  exact ((hV.preimage hf).measure_ne_zero μ ⟨x, hxV⟩) (measure_mono_null hsubset hnull)

variable {S G E : Type*} [Semigroup S] [TopologicalSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] [Group G] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The compact-host form of the weak-neighborhood return criterion in Theorem 4.2(iii).
Almost weak stability is equivalent to assigning measure one to every weak return set. -/
theorem almostWeaklyStable_iff_weakReturnFullMeasure
    (i : G →ₙ* S) (hi : Continuous i) (hinjective : Function.Injective i)
    (hleft : ∀ s : S, Continuous (fun t => s * t)) (habsorb : ∀ s : S, ∃ g : G, i g = i 1 * s)
    (ρ : S →ₙ* (E →L[ℂ] E)) (x : E)
    (hcontinuous : Continuous (fun s => toWeakSpace ℂ E (ρ s x)))
    (μ : Measure S) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    (∃ s : S, ρ s x = 0) ↔ ∀ U : Set (WeakSpace ℂ E), IsOpen U → 0 ∈ U →
      μ ((fun s => toWeakSpace ℂ E (ρ s x)) ⁻¹' U) = 1 := by
  let φ : G → WeakSpace ℂ E := fun g => toWeakSpace ℂ E (ρ (i g) x)
  have hφ : Continuous φ := hcontinuous.comp hi
  obtain ⟨ν, hνprobability, _, hνsupport, hμ⟩ :=
    exists_fullSupportProbability_groupIdeal i hi hinjective hleft habsorb μ
  have hreturn (U : Set (WeakSpace ℂ E)) (hU : IsOpen U) :
      μ ((fun s => toWeakSpace ℂ E (ρ s x)) ⁻¹' U) = ν (φ ⁻¹' U) := by
    rw [hμ, Measure.map_apply hi.measurable (hU.preimage hcontinuous).measurableSet]
    rfl
  have hidentity := exists_annihilator_iff_group_identity i ρ habsorb x
  constructor
  · intro hx U hU hUzero
    have hpoint (g : G) : ρ (i g) x = 0 := by
      calc
        ρ (i g) x = ρ (i (g * 1)) x := by rw [mul_one]
        _ = ρ (i g) (ρ (i 1) x) := by simp only [map_mul]; rfl
        _ = 0 := by rw [hidentity.mp hx, map_zero]
    have hpreimage : φ ⁻¹' U = univ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      simpa only [φ, hpoint, map_zero] using hUzero
    rw [hreturn U hU, hpreimage, measure_univ]
  · intro h
    have hpoint := continuous_eq_const_of_measure_preimage_eq_one hφ
      (fun U hU hUzero => (hreturn U hU).symm.trans (h U hU hUzero)) (1 : G)
    apply hidentity.mpr
    apply (toWeakSpace ℂ E).injective
    simpa only [φ, map_zero] using hpoint

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.StableOperator -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/






/-!
# The Haar and mean criteria on the weak operator closure

For the operator closure itself, the abstract annihilator condition is exactly
membership of zero in the weak closure of the original vector orbit.
-/

section

open MeasureTheory Set

namespace Mixing.JdLGBridge

variable {S E : Type*} [Semigroup S] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (π : S →ₙ* (E →L[ℂ] E))

/-- Left translations of the weak operator closure are continuous. -/
theorem continuous_leftTranslate_weakOperatorClosure (s : weakOperatorClosure π) :
    Continuous (fun t : weakOperatorClosure π => s * t) :=
  continuous_const_mul s

/-- The orbit map of the weak operator closure is continuous into the weak space. -/
theorem continuous_weakOrbit_closureAction (x : E) :
    Continuous (fun s : weakOperatorClosure π => toWeakSpace ℂ E (closureAction π s x)) :=
  WeakBilin.continuous_of_continuous_eval _ fun f =>
    (ContinuousLinearMapWOT.continuous_dual_apply x f).comp continuous_subtype_val

/-- A scalar coefficient of the action of the weak operator closure is continuous. -/
theorem continuous_closureAction_coefficient (x : E) (f : StrongDual ℂ E) :
    Continuous (fun s : weakOperatorClosure π => f (closureAction π s x)) :=
  (ContinuousLinearMapWOT.continuous_dual_apply x f).comp continuous_subtype_val

variable [CompactSpace (weakOperatorClosure π)] [MeasurableSpace (weakOperatorClosure π)]
  [BorelSpace (weakOperatorClosure π)]

/-- The compact-host mean version of Lemma 4.1 for an actual operator representation.
The mean acts on the continuous functions of the weak operator closure. -/
theorem weakOrbitClosure_iff_compactMeanMoments
    (K : GroupIdeal (weakOperatorClosure π)) [CompactSpace K.carrier]
    [MeasurableSpace K.carrier] [BorelSpace K.carrier]
    (m : LeftInvariantContinuousMean (continuous_leftTranslate_weakOperatorClosure π)) (x : E) :
    ((0 : WeakSpace ℂ E) ∈ closure (range fun s : S => toWeakSpace ℂ E (π s x)) ↔
      ∀ (p : ℝ) (hp : 0 < p) (f : StrongDual ℂ E),
        compactCoefficientMoment m (closureAction π) x f
          (continuous_closureAction_coefficient π x f) p hp = 0) ∧
    ((0 : WeakSpace ℂ E) ∈ closure (range fun s : S => toWeakSpace ℂ E (π s x)) ↔
      ∃ (p : ℝ) (hp : 0 < p), ∀ f : StrongDual ℂ E,
        compactCoefficientMoment m (closureAction π) x f
          (continuous_closureAction_coefficient π x f) p hp = 0) := by
  let i : K.carrier →ₙ* weakOperatorClosure π := ⟨Subtype.val, fun _ _ => rfl⟩
  have habsorb (s : weakOperatorClosure π) : ∃ g : K.carrier, i g = i 1 * s :=
    ⟨⟨K.identity * s, K.mul_mem_right K.identity_mem s⟩, rfl⟩
  have hmean := almostWeaklyStable_iff_continuousMeanMoments m i continuous_subtype_val
    Subtype.val_injective habsorb (closureAction π) x (continuous_closureAction_coefficient π x)
  have hstable := stable_iff_zero_mem_weakOrbitClosure (π := π)
    (isCompact_iff_compactSpace.mpr inferInstance) x
  exact ⟨hstable.symm.trans hmean.1, hstable.symm.trans hmean.2⟩

/-- The compact-host weak-return form of Theorem 4.2(iii) for the actual operator
representation and an invariant Borel probability on the weak operator closure. -/
theorem weakOrbitClosure_iff_compactWeakReturnFullMeasure
    (K : GroupIdeal (weakOperatorClosure π)) [CompactSpace K.carrier]
    [MeasurableSpace K.carrier] [BorelSpace K.carrier] (x : E)
    (μ : Measure (weakOperatorClosure π)) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] :
    (0 : WeakSpace ℂ E) ∈ closure (range fun s : S => toWeakSpace ℂ E (π s x)) ↔
      ∀ U : Set (WeakSpace ℂ E), IsOpen U → 0 ∈ U →
        μ ((fun s => toWeakSpace ℂ E (closureAction π s x)) ⁻¹' U) = 1 := by
  let i : K.carrier →ₙ* weakOperatorClosure π := ⟨Subtype.val, fun _ _ => rfl⟩
  have habsorb (s : weakOperatorClosure π) : ∃ g : K.carrier, i g = i 1 * s :=
    ⟨⟨K.identity * s, K.mul_mem_right K.identity_mem s⟩, rfl⟩
  have hret := almostWeaklyStable_iff_weakReturnFullMeasure i continuous_subtype_val
    Subtype.val_injective (continuous_leftTranslate_weakOperatorClosure π) habsorb
    (closureAction π) x (continuous_weakOrbit_closureAction π x) μ
  have hstable := stable_iff_zero_mem_weakOrbitClosure (π := π)
    (isCompact_iff_compactSpace.mpr inferInstance) x
  exact hstable.symm.trans hret

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.StableBiMean -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-!
# The group ideal of a bi-invariant mean

A bi-invariant mean on a compact semitopological semigroup gives a compact group ideal.
The ideal is the support of the regular probability measure representing the mean.
-/

section

open MeasureTheory Set
open scoped CompactlySupported

namespace Mixing.JdLGBridge

/-- For a continuous map from a compact Hausdorff space, pushing forward a regular measure
takes its support to the image of its support. -/
theorem support_map_eq_image_of_compact {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure X) [μ.Regular]
    {f : X → Y} (hf : Continuous f) : (μ.map f).support = f '' μ.support := by
  have hclosed : IsClosed (f '' μ.support) :=
    ((Measure.isClosed_support (μ := μ)).isCompact.image hf).isClosed
  apply le_antisymm
  · apply Measure.support_subset_of_isClosed hclosed
    change (μ.map f) (f '' μ.support)ᶜ = 0
    rw [Measure.map_apply hf.measurable hclosed.isOpen_compl.measurableSet]
    apply measure_mono_null _ (Measure.measure_compl_support_of_regular (μ := μ))
    exact fun x hx hxSupport => hx ⟨x, hxSupport, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Measure.support_eq_forall_isOpen] at hx ⊢
    intro U hxU hU
    rw [Measure.map_apply hf.measurable hU.measurableSet]
    exact hx _ hxU (hU.preimage hf)

section Ideal

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S]

/-- The support of a regular two-sided invariant probability is a compact group ideal. -/
theorem exists_groupIdeal_of_biInvariantProbability
    (hleft : ∀ s : S, Continuous (s * ·)) (hright : ∀ s : S, Continuous (· * s))
    (μ : Measure S) [IsProbabilityMeasure μ] [μ.Regular]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] :
    ∃ K : GroupIdeal S, K.carrier = μ.support := by
  have hL (s : S) : (s * ·) '' μ.support = μ.support := by
    rw [← support_map_eq_image_of_compact μ (hleft s),
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]
  have hR (s : S) : (· * s) '' μ.support = μ.support := by
    rw [← support_map_eq_image_of_compact μ (hright s),
      Measure.IsMulRightInvariant.map_mul_right_eq_self]
  have hn : μ.support.Nonempty := by
    by_contra h
    have hEmpty := Set.not_nonempty_iff_eq_empty.mp h
    have hnull := Measure.measure_compl_support_of_regular (μ := μ)
    simp [hEmpty] at hnull
  have hclosed : IsCompact μ.support := (Measure.isClosed_support (μ := μ)).isCompact
  have hleftMem (s : S) {a : S} (ha : a ∈ μ.support) : s * a ∈ μ.support :=
    hL s ▸ ⟨a, ha, rfl⟩
  have hrightMem {a : S} (ha : a ∈ μ.support) (s : S) : a * s ∈ μ.support :=
    hR s ▸ ⟨a, ha, rfl⟩
  obtain ⟨e, he, hee⟩ := exists_idempotent_in_compact_subsemigroup hright μ.support hn hclosed
    (fun a _ _ hb => hleftMem a hb)
  have hleftId {a : S} (ha : a ∈ μ.support) : e * a = a := by
    obtain ⟨b, _, rfl⟩ := show a ∈ (e * ·) '' μ.support from (hL e).symm ▸ ha
    rw [← mul_assoc, hee]
  have hrightId {a : S} (ha : a ∈ μ.support) : a * e = a := by
    obtain ⟨b, _, rfl⟩ := show a ∈ (· * e) '' μ.support from (hR e).symm ▸ ha
    rw [mul_assoc, hee]
  refine ⟨⟨μ.support, e, he, hleftMem, @hrightMem, @hleftId, @hrightId, ?_⟩, rfl⟩
  intro a ha
  obtain ⟨b, hb, hab⟩ := show e ∈ (a * ·) '' μ.support from (hL a).symm ▸ he
  obtain ⟨c, hc, hca⟩ := show e ∈ (· * a) '' μ.support from (hR a).symm ▸ he
  change a * b = e at hab
  change c * a = e at hca
  have hcb : c = b := calc
    c = c * e := (hrightId hc).symm
    _ = c * (a * b) := by rw [hab]
    _ = (c * a) * b := (mul_assoc _ _ _).symm
    _ = e * b := by rw [hca]
    _ = b := hleftId hb
  exact ⟨b, hb, hcb ▸ hca, hab⟩

namespace LeftInvariantContinuousMean

variable {hleft : ∀ s : S, Continuous (s * ·)} (m : LeftInvariantContinuousMean hleft)

/-- Right invariance for a left-invariant positive functional. -/
def IsRightInvariant (hright : ∀ s : S, Continuous (· * s)) : Prop :=
  ∀ (s : S) (f : C_c(S, ℝ)),
    m.functional (compactRealFunction (fun t => f (t * s)) (f.continuous.comp (hright s))) =
      m.functional f

/-- Right invariance of the mean gives right invariance of the representing measure. -/
theorem rieszMeasure_rightInvariant {hright : ∀ s : S, Continuous (· * s)}
    (hm : m.IsRightInvariant hright) : Measure.IsMulRightInvariant
      (RealRMK.rieszMeasure m.functional) := by
  constructor
  intro s
  let μ := RealRMK.rieszMeasure m.functional
  let translation : S → S := fun t => t * s
  have htranslation : Continuous translation := hright s
  have : IsFiniteMeasure (μ.map translation) := μ.isFiniteMeasure_map translation
  have : (μ.map translation).InnerRegular := Measure.InnerRegular.map_of_continuous htranslation
  change μ.map translation = μ
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf : AEStronglyMeasurable (fun t => f t) (μ.map translation) :=
    f.continuous.aestronglyMeasurable
  rw [integral_map htranslation.measurable.aemeasurable hf]
  have h := RealRMK.integral_rieszMeasure m.functional
    (compactRealFunction (fun t => f (t * s)) (f.continuous.comp (hright s)))
  exact h.trans ((hm s f).trans (RealRMK.integral_rieszMeasure m.functional f).symm)

/-- The forward implication in the minimal-idempotent criterion of Theorem 1.1,
from a bi-invariant mean on continuous functions to a compact group ideal. -/
theorem exists_compact_groupIdeal_of_biInvariant {hright : ∀ s : S, Continuous (· * s)}
    (hm : m.IsRightInvariant hright) : ∃ K : GroupIdeal S, IsCompact K.carrier := by
  have := m.rieszMeasure_rightInvariant hm
  obtain ⟨K, hK⟩ := exists_groupIdeal_of_biInvariantProbability hleft hright
    (RealRMK.rieszMeasure m.functional)
  exact ⟨K, hK ▸ (Measure.isClosed_support.isCompact :
    IsCompact (RealRMK.rieszMeasure m.functional).support)⟩

/-- A normalized bi-invariant mean gives a unique minimal idempotent. -/
theorem existsUnique_minimalIdempotent_of_biInvariant {hright : ∀ s : S, Continuous (· * s)}
    (hm : m.IsRightInvariant hright) : ∃! e : S, IsMinimalIdempotent e :=
  (exists_compact_groupIdeal_iff_existsUnique_minimalIdempotent hright).mp
    (m.exists_compact_groupIdeal_of_biInvariant hm)

end LeftInvariantContinuousMean

/-- Lemma 4.1 on a compact semitopological host with a bi-invariant mean. The compact
group ideal is obtained from the mean, supplying all the assumptions of the criterion. -/
theorem almostWeaklyStable_iff_biInvariantMeanMoments
    {hleft : ∀ s : S, Continuous (s * ·)} {hright : ∀ s : S, Continuous (· * s)}
    (m : LeftInvariantContinuousMean hleft) (hm : m.IsRightInvariant hright)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : S →ₙ* (E →L[ℂ] E)) (x : E)
    (hcontinuous : ∀ f : StrongDual ℂ E, Continuous (fun s => f (ρ s x))) :
    ((∃ s : S, ρ s x = 0) ↔ ∀ (p : ℝ) (hp : 0 < p) (f : StrongDual ℂ E),
        compactCoefficientMoment m ρ x f (hcontinuous f) p hp = 0) ∧
      ((∃ s : S, ρ s x = 0) ↔ ∃ (p : ℝ) (hp : 0 < p), ∀ f : StrongDual ℂ E,
        compactCoefficientMoment m ρ x f (hcontinuous f) p hp = 0) := by
  obtain ⟨K, hK⟩ := m.exists_compact_groupIdeal_of_biInvariant hm
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K.carrier := borel K.carrier
  let : BorelSpace K.carrier := ⟨rfl⟩
  let i : K.carrier →ₙ* S := ⟨Subtype.val, fun _ _ => rfl⟩
  have habsorb (s : S) : ∃ g : K.carrier, i g = i 1 * s :=
    ⟨⟨K.identity * s, K.mul_mem_right K.identity_mem s⟩, rfl⟩
  exact almostWeaklyStable_iff_continuousMeanMoments m i continuous_subtype_val
    Subtype.val_injective habsorb ρ x hcontinuous

end Ideal

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.MeasuredTransfer -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/






/-!
# Transfer of measured means to the compact operator closure

Pull a continuous test back to the measured semigroup and apply the
given mean on L∞. The Riesz measure of the resulting functional permits
the invariance identity to extend from represented elements to their
closure. This is the bridge in Lemma 4.1 and Theorem 4.2.
-/

section

open MeasureTheory Set
open scoped CompactlySupported ENNReal Topology

namespace Mixing.JdLGBridge.MeasuredMean

variable {S : Type*} [MeasurableSpace S] {measure : Measure S}

/-- Right invariance on essentially bounded measurable representatives. -/
def IsRightInvariant [Mul S] (m : MeasuredMean measure) : Prop :=
  ∀ (s : S) (f : S → ℝ) (hf : MemLp f ∞ measure) (ht : MemLp (f ∘ (· * s)) ∞ measure),
    m.value (f ∘ (· * s)) ht = m.value f hf

section Transfer

variable {T : Type*} [Semigroup S] [Semigroup T] [TopologicalSpace T] [CompactSpace T]
  [T2Space T] [MeasurableSpace T] [BorelSpace T]
  (m : MeasuredMean measure) (i : S →ₙ* T) (hi : Measurable i)
  (hleft : ∀ t : T, Continuous (t * ·)) (hright : ∀ t : T, Continuous (· * t))

include hi

omit [T2Space T] in
theorem memLp_comp (f : C_c(T, ℝ)) : MemLp (f ∘ i) ∞ measure :=
  memLp_top_of_bound (f.continuous.measurable.comp hi).aestronglyMeasurable
    ‖f.toContinuousMap‖ (ae_of_all _ fun s ↦ f.toContinuousMap.norm_coe_le_norm (i s))

/-- Restrict a measured mean to pullbacks of continuous functions. -/
noncomputable def continuousFunctional : C_c(T, ℝ) →ₚ[ℝ] ℝ where
  toFun f := m.value (f ∘ i) (memLp_comp i hi f)
  map_add' f g := (m.value_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans
    (m.value_add (memLp_comp i hi f) (memLp_comp i hi g))
  map_smul' c f := (m.value_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans
    (m.value_smul c (memLp_comp i hi f))
  monotone' _ _ h := m.value_mono (ae_of_all _ fun s ↦ h (i s))

omit [T2Space T] in
theorem continuousFunctional_one :
    m.continuousFunctional i hi (compactRealFunction (fun _ ↦ 1) continuous_const) = 1 :=
  (m.value_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans m.value_one

omit [Semigroup S] [Semigroup T] hi in
/-- Invariance of a normalized positive functional extends from a dense set
of translations to the whole compact semitopological host. -/
theorem continuousFunctional_translate_of_dense {X : Type*} (j : X → T)
    (Φ : C_c(T, ℝ) →ₚ[ℝ] ℝ)
    (hunit : Φ (compactRealFunction (fun _ ↦ 1) continuous_const) = 1)
    (L : T → T → T) (hL₁ : ∀ t, Continuous fun s ↦ L s t)
    (hL₂ : ∀ s, Continuous (L s)) (hd : DenseRange j)
    (hinv : ∀ s : X, ∀ f : C_c(T, ℝ),
      Φ (compactRealFunction (f ∘ L (j s)) (f.continuous.comp (hL₂ (j s)))) = Φ f)
    (t : T) (f : C_c(T, ℝ)) :
    Φ (compactRealFunction (f ∘ L t) (f.continuous.comp (hL₂ t))) = Φ f := by
  let μ := RealRMK.rieszMeasure Φ
  have hμ : IsProbabilityMeasure μ := by
    apply isProbabilityMeasure_iff_real.mpr
    have h := (RealRMK.integral_rieszMeasure Φ
      (compactRealFunction (fun _ : T ↦ 1) continuous_const)).trans
        hunit
    change (∫ _ : T, (1 : ℝ) ∂μ) = 1 at h
    simpa only [integral_const, smul_eq_mul, mul_one] using h
  have hcont : Continuous fun s ↦ ∫ z, f (L s z) ∂μ :=
    continuous_integral_of_separatelyContinuous μ (fun s z ↦ f (L s z))
      (fun z ↦ f.continuous.comp (hL₁ z)) (fun s ↦ f.continuous.comp (hL₂ s))
      ‖f.toContinuousMap‖ (fun s z ↦ f.toContinuousMap.norm_coe_le_norm (L s z))
  have hr (s : T) : (∫ z, f (L s z) ∂μ) =
      Φ (compactRealFunction (f ∘ L s) (f.continuous.comp (hL₂ s))) :=
    RealRMK.integral_rieszMeasure Φ
      (compactRealFunction (f ∘ L s) (f.continuous.comp (hL₂ s)))
  have he := hd.equalizer hcont (continuous_const (y := Φ f))
    (funext fun s ↦ (hr (j s)).trans (hinv s f))
  exact (hr t).symm.trans (congrFun he t)

/-- A left-invariant mean transfers to the compact host of a dense measurable
representation. Measurability is the only regularity required of the map. -/
noncomputable def toContinuousMean (hd : DenseRange i) (hm : m.IsLeftInvariant) :
    LeftInvariantContinuousMean hleft where
  functional := m.continuousFunctional i hi
  normalized := m.continuousFunctional_one i hi
  translate t f := by
    apply continuousFunctional_translate_of_dense i (m.continuousFunctional i hi)
      (m.continuousFunctional_one i hi) (· * ·) hright hleft hd _ t f
    intro s g
    have hEq (a : S) : g (i s * i a) = g (i (s * a)) := by rw [map_mul i]
    have htr : MemLp ((g ∘ i) ∘ (s * ·)) ∞ measure := (memLp_comp i hi
      (compactRealFunction (g ∘ (i s * ·)) (g.continuous.comp (hleft (i s))))).ae_eq
        (ae_of_all _ hEq)
    exact (m.value_congr_ae (ae_of_all _ hEq)).trans (hm s _ (memLp_comp i hi g) htr)

theorem toContinuousMean_rightInvariant (hd : DenseRange i) (hm : m.IsLeftInvariant)
    (hmr : m.IsRightInvariant) :
    (m.toContinuousMean i hi hleft hright hd hm).IsRightInvariant hright := by
  intro t f
  apply continuousFunctional_translate_of_dense i (m.continuousFunctional i hi)
    (m.continuousFunctional_one i hi) (fun s z ↦ z * s) hleft hright hd _ t f
  intro s g
  have hEq (a : S) : g (i a * i s) = g (i (a * s)) := by rw [map_mul i]
  have htr : MemLp ((g ∘ i) ∘ (· * s)) ∞ measure := (memLp_comp i hi
    (compactRealFunction (g ∘ (· * i s)) (g.continuous.comp (hright (i s))))).ae_eq
      (ae_of_all _ hEq)
  exact (m.value_congr_ae (ae_of_all _ hEq)).trans (hmr s _ (memLp_comp i hi g) htr)

end Transfer

open Filter

/-- Lower left Banach density of a measurable set, defined using all
left-invariant means on the given measure space. -/
noncomputable def lowerBanachDensity [Semigroup S] (A : Set S) (hA : MeasurableSet A) : ℝ :=
  sInf {r : ℝ | ∃ m : MeasuredMean measure, m.IsLeftInvariant ∧ m.mass A hA = r}

theorem lowerBanachDensity_eq_one_iff [Semigroup S] (m : MeasuredMean measure)
    (hm : m.IsLeftInvariant) (A : Set S) (hA : MeasurableSet A) :
    lowerBanachDensity (measure := measure) A hA = 1 ↔
      ∀ m : MeasuredMean measure, m.IsLeftInvariant → m.mass A hA = 1 := by
  unfold lowerBanachDensity
  constructor
  · intro h n hn
    have hbounded : BddBelow {r : ℝ | ∃ m : MeasuredMean measure, m.IsLeftInvariant ∧
        m.mass A hA = r} := ⟨0, fun _ ⟨q, _, hq⟩ ↦ hq ▸ q.mass_nonneg hA⟩
    exact le_antisymm (n.mass_le_one hA)
      (h ▸ csInf_le hbounded ⟨n, hn, rfl⟩)
  · intro h
    have heq : {r : ℝ | ∃ m : MeasuredMean measure, m.IsLeftInvariant ∧ m.mass A hA = r} = {1} := by
      ext r
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact mem_singleton_iff.2 (h q hq)
      · rintro hr
        exact ⟨m, hm, (h m hm).trans (mem_singleton_iff.1 hr).symm⟩
    rw [heq, csInf_singleton]

end Mixing.JdLGBridge.MeasuredMean
end

/-! ## Mixing.SupportingJdLG.AverageLimits -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-!
# Limits of Følner test averages

Bounded continuous tests have limits along each ultrafilter refining the
averaging filter. These limits define a positive normalized functional.
Asymptotic left invariance makes it left invariant on the dense image,
and its restriction to the compact group ideal is normalized Haar.
-/

section

open Filter MeasureTheory Set
open scoped CompactlySupported Topology

namespace Mixing.JdLGBridge

section Limit

variable {T I : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
  [MeasurableSpace T] [BorelSpace T]
  (ν : I → Measure T) (hprob : ∀ n, IsProbabilityMeasure (ν n))

/-- The normalized average of a continuous test at one stage. -/
noncomputable def continuousTestIntegral (n : I) (f : C_c(T, ℝ)) : ℝ :=
  ∫ t, f t ∂ν n

include hprob

omit [T2Space T] [BorelSpace T] in
private theorem exists_ultrafilter_test_limit (u : Ultrafilter I) (f : C_c(T, ℝ)) :
    ∃ a : ℝ, Tendsto (fun n ↦ continuousTestIntegral ν n f) u (𝓝 a) := by
  let g := fun n ↦ continuousTestIntegral ν n f
  have hb (n : I) : ‖g n‖ ≤ ‖f.toContinuousMap‖ := by
    let : IsProbabilityMeasure (ν n) := hprob n
    have h := norm_integral_le_of_norm_le_const (μ := ν n) (f := fun t ↦ f t)
      (ae_of_all _ fun t ↦ f.toContinuousMap.norm_coe_le_norm t)
    simpa only [g, continuousTestIntegral, probReal_univ, mul_one] using h
  have hmem : Metric.closedBall (0 : ℝ) ‖f.toContinuousMap‖ ∈ u.map g := by
    change g ⁻¹' Metric.closedBall 0 ‖f.toContinuousMap‖ ∈ u
    have hset : g ⁻¹' Metric.closedBall 0 ‖f.toContinuousMap‖ = univ := by
      ext n
      simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
      exact hb n
    rw [hset]
    exact univ_mem
  obtain ⟨a, _, ha⟩ :=
    (isCompact_closedBall (0 : ℝ) ‖f.toContinuousMap‖).ultrafilter_le_nhds' (u.map g) hmem
  exact ⟨a, ha⟩

variable {S : Type*} [Semigroup S] [Semigroup T] [SeparatelyContinuousMul T]

/-- Convergence of the average of each continuous test on a compact host
with a group ideal, from the left translation condition on the dense
represented semigroup. This test condition follows from total variation
Følner convergence of the probabilities. -/
theorem tendsto_testIntegral_of_left_asymptoticInvariant
    (l : Filter I) (i : S →ₙ* T) (hi : DenseRange i)
    (K : GroupIdeal T) [CompactSpace K.carrier] [IsTopologicalGroup K.carrier]
    [MeasurableSpace K.carrier] [BorelSpace K.carrier]
    (hFolner : ∀ (s : S) (f : C_c(T, ℝ)),
      Tendsto (fun n ↦ continuousTestIntegral ν n
        (compactRealFunction (f ∘ (i s * ·)) (f.continuous.comp (continuous_const_mul (i s)))) -
        continuousTestIntegral ν n f) l (𝓝 0))
    (f : C_c(T, ℝ)) :
    Tendsto (fun n ↦ continuousTestIntegral ν n f) l
      (𝓝 (∫ g : K.carrier, f g ∂normalizedHaar K.carrier)) := by
  apply (tendsto_iff_ultrafilter _ _ _).2
  intro u hu
  let a := fun g ↦ (exists_ultrafilter_test_limit ν hprob u g).choose
  have ha (g : C_c(T, ℝ)) :
      Tendsto (fun n ↦ continuousTestIntegral ν n g) u (𝓝 (a g)) :=
    (exists_ultrafilter_test_limit ν hprob u g).choose_spec
  have hint (g : C_c(T, ℝ)) (n : I) : Integrable (fun t ↦ g t) (ν n) :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  let Φ : C_c(T, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := a
      map_add' := fun g h ↦ by
        apply tendsto_nhds_unique (ha (g + h))
        have he (n : I) : continuousTestIntegral ν n (g + h) =
            continuousTestIntegral ν n g + continuousTestIntegral ν n h :=
          integral_add (hint g n) (hint h n)
        simpa only [he] using (ha g).add (ha h)
      map_smul' := fun r g ↦ by
        change a (r • g) = r * a g
        apply tendsto_nhds_unique (ha (r • g))
        have he (n : I) : continuousTestIntegral ν n (r • g) =
            r * continuousTestIntegral ν n g :=
          integral_smul r (fun t ↦ g t)
        simpa only [he] using (ha g).const_mul r
      monotone' := fun g h hgh ↦
        le_of_tendsto_of_tendsto' (ha g) (ha h) fun n ↦
          integral_mono (hint g n) (hint h n) fun t ↦ hgh t }
  have hunit : Φ (compactRealFunction (fun _ ↦ 1) continuous_const) = 1 := by
    apply tendsto_nhds_unique (ha _)
    have he (n : I) : continuousTestIntegral ν n
        (compactRealFunction (fun _ ↦ 1) continuous_const) = 1 := by
      let : IsProbabilityMeasure (ν n) := hprob n
      unfold continuousTestIntegral
      exact integral_eq_const (ae_of_all _ fun _ ↦ rfl)
    simpa only [he] using (tendsto_const_nhds (x := (1 : ℝ)) (f := (u : Filter I)))
  have hL (t : T) : Continuous (t * ·) := continuous_const_mul t
  have hInv (s : S) (g : C_c(T, ℝ)) :
      Φ (compactRealFunction (g ∘ (i s * ·)) (g.continuous.comp (hL (i s)))) = Φ g := by
    let gs := compactRealFunction (g ∘ (i s * ·)) (g.continuous.comp (hL (i s)))
    have hv := tendsto_nhds_unique ((ha gs).sub (ha g)) ((hFolner s g).mono_left hu)
    exact sub_eq_zero.mp hv
  let m : LeftInvariantContinuousMean hL := ⟨Φ, hunit,
    MeasuredMean.continuousFunctional_translate_of_dense i Φ hunit (· * ·)
      (fun t ↦ continuous_mul_const t) hL hi hInv⟩
  let j : K.carrier →ₙ* T := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  have habsorb (t : T) : ∃ g : K.carrier, j g = j 1 * t :=
    ⟨⟨K.identity * t, K.mul_mem_right K.identity_mem t⟩, rfl⟩
  have hvalue := m.apply_eq_groupIdealHaar j continuous_subtype_val Subtype.val_injective habsorb f
  exact hvalue ▸ ha f

end Limit

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.MeasuredCriteria -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/




/-!
# Stability criteria on measured semigroups

The compact-host moment characterization pulls back to the given measured
semigroup, where an arbitrary left-invariant L∞ mean and lower left Banach
density give equivalent criteria.
-/

section

open MeasureTheory Set
open scoped CompactlySupported ENNReal Topology

namespace Mixing.JdLGBridge

variable {S E : Type*} [Semigroup S] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (π : S →ₙ* (E →L[ℂ] E))
  [CompactSpace (weakOperatorClosure π)] [MeasurableSpace (weakOperatorClosure π)]
  [BorelSpace (weakOperatorClosure π)]
  (hπ : Measurable (closureInclusion π))

/-- The upper bound of a coefficient on the compact operator closure. -/
noncomputable def coefficientBound (x : E) (f : StrongDual ℂ E) : ℝ :=
  ‖(⟨(fun s ↦ f (closureAction π s x)), continuous_closureAction_coefficient π x f⟩ :
    C(weakOperatorClosure π, ℂ))‖

omit [MeasurableSpace S] [MeasurableSpace (weakOperatorClosure π)]
  [BorelSpace (weakOperatorClosure π)] in
theorem norm_coefficient_le_coefficientBound (x : E) (f : StrongDual ℂ E) (s : S) :
    ‖f (π s x)‖ ≤ coefficientBound π x f := by
  let g : C(weakOperatorClosure π, ℂ) :=
    ⟨(fun t ↦ f (closureAction π t x)), continuous_closureAction_coefficient π x f⟩
  exact g.norm_coe_le_norm (closureInclusion π s)

include hπ

omit [CompactSpace (weakOperatorClosure π)] in
theorem measurable_coefficient (x : E) (f : StrongDual ℂ E) :
    Measurable fun s : S ↦ f (π s x) :=
  (continuous_closureAction_coefficient π x f).measurable.comp hπ

omit [CompactSpace (weakOperatorClosure π)] in
theorem measurableSet_weakReturn (x : E) {U : Set (WeakSpace ℂ E)} (hU : IsOpen U) :
    MeasurableSet ((fun s : S ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U) :=
  (hU.preimage (continuous_weakOrbit_closureAction π x)).measurableSet.preimage hπ

/-- Bi-amenability of the measured semigroup supplies admissibility for a
relatively weakly compact, measurably represented semigroup. This is the
measured-semigroup case of Corollary 1.4. -/
theorem admissible_of_measuredBiInvariantMean (b : MeasuredMean μ)
    (hbL : b.IsLeftInvariant) (hbR : b.IsRightInvariant) : IsJdLGAdmissible π := by
  let m := b.toContinuousMean (closureInclusion π) hπ
    (fun t ↦ continuous_const_mul t) (fun t ↦ continuous_mul_const t)
    (denseRange_closureInclusion π) hbL
  have hR : m.IsRightInvariant (fun t ↦ continuous_mul_const t) :=
    b.toContinuousMean_rightInvariant (closureInclusion π) hπ
      (fun t ↦ continuous_const_mul t) (fun t ↦ continuous_mul_const t)
      (denseRange_closureInclusion π) hbL hbR
  exact ⟨isCompact_iff_compactSpace.mpr inferInstance,
    m.existsUnique_minimalIdempotent_of_biInvariant hR⟩

/-- The coefficient moment in part (ii) of Theorem 4.2. -/
noncomputable def measuredCoefficientMoment (m : MeasuredMean μ)
    (x : E) (f : StrongDual ℂ E) (p : ℝ) (hp : 0 < p) : ℝ :=
  m.value (fun s ↦ ‖f (π s x)‖ ^ p)
    (MeasuredMean.memLp_norm_rpow (measurable_coefficient π hπ x f) hp
      (norm_coefficient_le_coefficientBound π x f))

/-- The equivalence between almost weak stability and all coefficient
moments in Theorem 4.2(i)–(ii), valid for any single positive exponent. -/
theorem stable_iff_measuredCoefficientMoments (hadm : IsJdLGAdmissible π) (m : MeasuredMean μ)
    (hm : m.IsLeftInvariant) (x : E) (p : ℝ) (hp : 0 < p) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ f : StrongDual ℂ E, measuredCoefficientMoment π hπ m x f p hp = 0 := by
  obtain ⟨K, hK⟩ := exists_groupIdeal_of_admissible hadm
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K.carrier := borel K.carrier
  let : BorelSpace K.carrier := ⟨rfl⟩
  let mT := m.toContinuousMean (closureInclusion π) hπ
    (continuous_leftTranslate_weakOperatorClosure π) (fun t ↦ continuous_mul_const t)
    (denseRange_closureInclusion π) hm
  have h := (weakOrbitClosure_iff_compactMeanMoments π K mT x).2
  rw [stable_iff_zero_mem_weakOrbitClosure hadm.1]
  refine ⟨fun hx f ↦ ?_, fun hs ↦ h.mpr ⟨p, hp, ?_⟩⟩
  · have hh := ((weakOrbitClosure_iff_compactMeanMoments π K mT x).1.mp hx) p hp f
    exact hh
  · intro f
    exact hs f

/-- Theorem 4.2(i)–(iii) stated through weakly open returns of full mean. -/
theorem stable_iff_measuredWeakReturns (hadm : IsJdLGAdmissible π) (m : MeasuredMean μ)
    (hm : m.IsLeftInvariant) (x : E) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ U : Set (WeakSpace ℂ E), ∀ hU : IsOpen U, 0 ∈ U →
        m.mass ((fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U)
          (measurableSet_weakReturn π hπ x hU) = 1 := by
  refine (stable_iff_measuredCoefficientMoments π hπ hadm m hm x 1 zero_lt_one).trans ?_
  exact (m.weakReturns_iff_coefficientMoments (fun s ↦ π s x)
    (fun _ hU ↦ measurableSet_weakReturn π hπ x hU) (measurable_coefficient π hπ x)
    (coefficientBound π x) (norm_coefficient_le_coefficientBound π x) 1 zero_lt_one).symm

/-- Theorem 4.2(i)–(iv) with literal lower left Banach density, the infimum
over the masses assigned by all left-invariant means. -/
theorem stable_iff_lowerBanachDensityWeakReturns (b : MeasuredMean μ)
    (hbL : b.IsLeftInvariant) (hbR : b.IsRightInvariant) (x : E) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ U : Set (WeakSpace ℂ E), ∀ hU : IsOpen U, 0 ∈ U →
        MeasuredMean.lowerBanachDensity (measure := μ)
          ((fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U)
          (measurableSet_weakReturn π hπ x hU) = 1 := by
  have hadm := admissible_of_measuredBiInvariantMean π hπ b hbL hbR
  constructor
  · intro hx U hU h0
    refine (MeasuredMean.lowerBanachDensity_eq_one_iff b hbL _ _).2 fun m hm ↦ ?_
    exact (stable_iff_measuredWeakReturns π hπ hadm m hm x).1 hx U hU h0
  · intro hh
    refine (stable_iff_measuredWeakReturns π hπ hadm b hbL x).2 fun U hU h0 ↦ ?_
    exact (MeasuredMean.lowerBanachDensity_eq_one_iff b hbL _ _).1 (hh U hU h0) b hbL

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.Orbits -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-!
# Norm-precompact orbits and reversibility

Under the norm-separation hypothesis of Theorem 3.1, a norm-precompact
orbit belongs to the reversible part. The argument applies the separation
hypothesis to the almost weakly stable component of the vector.
-/

section

namespace Mixing.JdLGBridge

open Set

variable {S 𝕜 E : Type*} [Semigroup S] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The orbit has a compact closure in the norm topology. -/
def HasPrecompactOrbit (π : S →ₙ* (E →L[𝕜] E)) (x : E) : Prop :=
  IsCompact (closure (Set.range fun s ↦ π s x))

private theorem weakOperatorClosure_apply_mem_normOrbitClosure
    (π : S →ₙ* (E →L[𝕜] E)) (x : E) (hx : HasPrecompactOrbit π x)
    (A : weakOperatorClosure π) : A.1 x ∈ closure (Set.range fun s ↦ π s x) := by
  let C := closure (Set.range fun s ↦ π s x)
  let weak := toWeakSpaceCLM 𝕜 E
  have hclosed : IsClosed (weak '' C) := (hx.image weak.continuous).isClosed
  let evaluate : (E →WOT[𝕜] E) → WeakSpace 𝕜 E := fun T ↦ weak (T x)
  have heval : Continuous evaluate :=
    WeakBilin.continuous_of_continuous_eval _ fun f ↦
      ContinuousLinearMapWOT.continuous_dual_apply x f
  have hsub : ((weakRepresentation π).srange : Set (E →WOT[𝕜] E)) ⊆
      evaluate ⁻¹' (weak '' C) := by
    rintro _ ⟨s, rfl⟩
    exact ⟨π s x, subset_closure ⟨s, rfl⟩, rfl⟩
  have hA := closure_minimal hsub (hclosed.preimage heval) A.2
  obtain ⟨y, hy, heq⟩ := hA
  exact ((toWeakSpace 𝕜 E).injective heq) ▸ hy

/-- The precompact-orbit-to-reversible implication in Theorem 3.1. The uniform
positive lower bound for each nonzero precompact orbit excludes any nonzero
almost weakly stable component. -/
theorem reversible_of_precompactOrbit_of_separated
    {π : S →ₙ* (E →L[𝕜] E)} (hπ : IsJdLGAdmissible π)
    (hseparated : ∀ y : E, y ≠ 0 → HasPrecompactOrbit π y →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s : S, δ ≤ ‖π s y‖)
    (x : E) (hx : HasPrecompactOrbit π x) : IsReversible (closureAction π) x := by
  obtain ⟨K, _⟩ := exists_groupIdeal_of_admissible hπ
  let P := K.projection (closureAction π)
  let y := x - P x
  have hyzero : P y = 0 := by
    change P (x - P x) = 0
    rw [map_sub, K.projection_apply_apply (closureAction π) x, sub_self]
  let changeVector : E → E := fun z ↦ z - P z
  have hcont : Continuous changeVector := continuous_id.sub P.continuous
  have hcomm (s : S) : P (π s x) = π s (P x) := by
    let A : weakOperatorClosure π := ⟨weakRepresentation π s, subset_closure ⟨s, rfl⟩⟩
    exact K.projection_commutes (closureAction π) A x
  have hsub : Set.range (fun s ↦ π s y) ⊆
      changeVector '' closure (Set.range (fun s ↦ π s x)) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨π s x, subset_closure ⟨s, rfl⟩, ?_⟩
    change π s x - P (π s x) = π s (x - P x)
    rw [hcomm, map_sub]
  have hC := hx.image hcont
  have hy : HasPrecompactOrbit π y :=
    hC.of_isClosed_subset isClosed_closure (closure_minimal hsub hC.isClosed)
  have hzero : (0 : E) ∈ closure (Set.range fun s ↦ π s y) := by
    have hp := weakOperatorClosure_apply_mem_normOrbitClosure π y hy K.identity
    change P y ∈ closure (Set.range fun s ↦ π s y) at hp
    simpa only [hyzero] using hp
  apply (K.reversible_iff_fixed (closureAction π) x).2
  by_contra hfix
  have hne : y ≠ 0 := fun hy ↦ hfix ((sub_eq_zero.mp hy).symm)
  obtain ⟨δ, hδ, hlower⟩ := hseparated y hne hy
  have hclosed : IsClosed {z : E | δ ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hsubset : Set.range (fun s : S ↦ π s y) ⊆ {z : E | δ ≤ ‖z‖} := by
    rintro _ ⟨s, rfl⟩
    exact hlower s
  have hδzero : δ ≤ ‖(0 : E)‖ := closure_minimal hsubset hclosed hzero
  exact hδ.not_ge (by simpa using hδzero)

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.ReversibleOrbits -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/
/- Adapted for the four-witness certificate: use FreeMonoid.toList
   for the pinned mathlib revision. -/









/-! # Compact norms of reversible orbits

A countable monoid generates a compact subgroup in a compact semitopological
group. An orbit of that subgroup is norm-separable by Hahn–Banach separation.
Baire category on the compact subgroup then upgrades weak orbit continuity
to norm continuity. The sequential criterion for compactness applies this
argument to an arbitrary sequence of points in the original orbit.
-/

section

open Filter Set Topology

namespace Mixing.JdLGBridge

section Bounds

variable {X 𝕜 E : Type*} [TopologicalSpace X] [CompactSpace X] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A weakly operator-continuous family indexed by a compact space is uniformly
bounded in operator norm on a Banach space. -/
theorem exists_operatorBound_of_compact_wot [CompleteSpace E] (A : X → E →L[𝕜] E)
    (hA : Continuous fun a ↦ ContinuousLinearMapWOT.ofCLM (A a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a, ‖A a‖ ≤ C := by
  have hpoint (x : E) : ∃ C, ∀ a, ‖A a x‖ ≤ C := by
    obtain ⟨C, hC⟩ := banach_steinhaus
      (g := fun a ↦ NormedSpace.inclusionInDoubleDual 𝕜 E (A a x)) fun f ↦ by
        have hcont : Continuous fun a ↦ ‖f (A a x)‖ :=
          ((ContinuousLinearMapWOT.continuous_dual_apply x f).comp hA).norm
        obtain ⟨B, hB⟩ := (isCompact_range hcont).bddAbove
        exact ⟨B, fun a ↦ hB (mem_range_self a)⟩
    refine ⟨C, fun a ↦ ?_⟩
    rw [← (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).norm_map (A a x)]
    exact hC a
  obtain ⟨C, hC⟩ := banach_steinhaus hpoint
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun a ↦ (hC a).trans (le_max_left _ _)⟩

end Bounds

section CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SeparatelyContinuousMul G]

private theorem exists_subgroup_topologicalClosure (M : Submonoid G) :
    ∃ H : Subgroup G, (H : Set G) = (M.topologicalClosure : Set G) := by
  let N := M.topologicalClosure
  have hInv {a : G} (ha : a ∈ N) : a⁻¹ ∈ N := by
    let A := (a * ·) '' (N : Set G)
    have hcompact : IsCompact A := M.isClosed_topologicalClosure.isCompact.image
      (continuous_const_mul a)
    have hnonempty : A.Nonempty := ⟨a * 1, 1, N.one_mem, rfl⟩
    have hmul : ∀ p ∈ A, ∀ q ∈ A, p * q ∈ A := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨p * (a * q), N.mul_mem hp (N.mul_mem ha hq), (mul_assoc a p (a * q)).symm⟩
    obtain ⟨e, he, hee⟩ := exists_idempotent_in_compact_subsemigroup continuous_mul_const
      A hnonempty hcompact hmul
    have he1 : e = 1 := mul_left_cancel (hee.trans (mul_one e).symm)
    obtain ⟨y, hy, hay⟩ := he
    change a * y = e at hay
    have hy1 : y = a⁻¹ := by calc
      y = a⁻¹ * (a * y) := by simp
      _ = a⁻¹ := by rw [hay, he1, mul_one]
    exact hy1 ▸ hy
  exact ⟨{ N with inv_mem' := hInv }, rfl⟩

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem isClosed_image_convex_toWeakSpace {C : Set E} [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [LocallyConvexSpace ℝ E] (hC : IsClosed C) (hcC : Convex ℝ C) :
    IsClosed (toWeakSpace 𝕜 E '' C) := by
  rw [← hC.closure_eq, hcC.toWeakSpace_closure 𝕜]
  exact isClosed_closure

variable (A : G →ₙ* (E →L[𝕜] E))

omit [CompactSpace G] [T2Space G] [SeparatelyContinuousMul G] in
private theorem continuous_weak_eval
    (hA : Continuous fun a ↦ ContinuousLinearMapWOT.ofCLM (A a)) (x : E) :
    Continuous fun a ↦ toWeakSpace 𝕜 E (A a x) :=
  WeakBilin.continuous_of_continuous_eval _ fun f ↦
    (ContinuousLinearMapWOT.continuous_dual_apply x f).comp hA

private theorem continuous_orbit_of_separable
    (hA : Continuous fun a ↦ ContinuousLinearMapWOT.ofCLM (A a)) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ a, ‖A a‖ ≤ C) (x : E)
    (hs : TopologicalSpace.IsSeparable (range fun a ↦ A a x)) :
    Continuous fun a ↦ A a x := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have hweak := continuous_weak_eval A hA x
  obtain ⟨D, hcD, hD⟩ := hs
  let : Countable D := hcD.to_subtype
  apply continuous_iff_continuousAt.2
  intro b
  apply Metric.tendsto_nhds.2
  intro ε hε
  let r := ε / (4 * C)
  have hr : 0 < r := div_pos hε (mul_pos (by norm_num) hC)
  let F (v : D) : Set G := {a | A a x ∈ Metric.closedBall (v : E) r}
  have hclosed (v : D) : IsClosed (F v) := by
    have hweakClosed := isClosed_image_convex_toWeakSpace (𝕜 := 𝕜)
      (Metric.isClosed_closedBall (x := (v : E)) (ε := r)) (convex_closedBall _ _)
    convert hweakClosed.preimage hweak using 1
    ext a
    simp only [F, mem_ofPred_eq, mem_preimage, mem_image]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩,
      fun ⟨y, hy, heq⟩ ↦ (toWeakSpace 𝕜 E).injective heq ▸ hy⟩
  have hcover : (⋃ v, F v) = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨v, hv, hva⟩ := Metric.mem_closure_iff.1 (hD (mem_range_self a)) r hr
    exact mem_iUnion.2 ⟨⟨v, hv⟩, hva.le⟩
  obtain ⟨v, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hba : (a * b⁻¹) * b = a := by simp [mul_assoc]
  have hev : ∀ᶠ g in 𝓝 b, (a * b⁻¹) * g ∈ F v := by
    apply (continuous_const_mul (a * b⁻¹)).continuousAt (x := b)
    change F v ∈ 𝓝 ((a * b⁻¹) * b)
    rw [hba]
    exact mem_interior_iff_mem_nhds.1 ha
  have hau : a ∈ F v := interior_subset ha
  have hav : A a x ∈ Metric.closedBall (v : E) r := hau
  filter_upwards [hev] with g hg
  have hd : dist (A ((a * b⁻¹) * g) x) (A a x) ≤ r + r :=
    (dist_triangle_right _ _ _).trans (add_le_add hg hav)
  have hfirst : A (b * a⁻¹) (A ((a * b⁻¹) * g) x) = A g x := by
    change (A (b * a⁻¹) * A ((a * b⁻¹) * g)) x = _
    rw [← map_mul]
    simp [mul_assoc]
  have hsecond : A (b * a⁻¹) (A a x) = A b x := by
    change (A (b * a⁻¹) * A a) x = _
    rw [← map_mul]
    simp [mul_assoc]
  calc
    dist (A g x) (A b x) =
        ‖A (b * a⁻¹) (A ((a * b⁻¹) * g) x - A a x)‖ := by
      rw [map_sub, hfirst, hsecond, dist_eq_norm]
    _ ≤ C * dist (A ((a * b⁻¹) * g) x) (A a x) := by
      rw [dist_eq_norm]
      exact (A (b * a⁻¹)).le_of_opNorm_le (hbound _) _
    _ ≤ C * (r + r) := mul_le_mul_of_nonneg_left hd hC.le
    _ < ε := by
      have hEq : C * (r + r) = ε / 2 := by
        dsimp only [r]
        field_simp
        ring
      rw [hEq]
      linarith

private theorem countable_submonoid_of_countable {M : Type*} [Monoid M] {s : Set M}
    (hs : s.Countable) : (Submonoid.closure s : Set M).Countable := by
  let : Countable s := hs.to_subtype
  let : Countable (FreeMonoid s) := FreeMonoid.toList.injective.countable
  rw [Submonoid.closure_eq_mrange]
  exact countable_range _

/-- A weakly continuous action of a compact semitopological group by bounded
operators on a Banach space has norm-compact orbits. The representation need
only be multiplicative. Its identity operator may be a projection. -/
theorem isCompact_normOrbit_of_wot [CompleteSpace E]
    (hA : Continuous fun a ↦ ContinuousLinearMapWOT.ofCLM (A a)) (x : E) :
    IsCompact (range fun a ↦ A a x) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  obtain ⟨C, hC, hbound⟩ := exists_operatorBound_of_compact_wot (fun a ↦ A a) hA
  apply IsSeqCompact.isCompact
  intro u hu
  choose g hg using hu
  let M : Submonoid G := Submonoid.closure (range g)
  obtain ⟨H, hH⟩ := exists_subgroup_topologicalClosure M
  have hMc : (M : Set G).Countable := countable_submonoid_of_countable (countable_range g)
  let D := (fun a : G ↦ A a x) '' (M : Set G)
  let V : Set E := Submodule.span ℝ D
  have hV : Convex ℝ V := (Submodule.span ℝ D).convex
  have hWeakClosed := isClosed_image_convex_toWeakSpace (𝕜 := 𝕜) isClosed_closure hV.closure
  have hWeakSub : (M : Set G) ⊆
      (fun a : G ↦ toWeakSpace 𝕜 E (A a x)) ⁻¹' (toWeakSpace 𝕜 E '' closure V) :=
    fun a ha ↦ ⟨A a x, subset_closure (Submodule.subset_span ⟨a, ha, rfl⟩), rfl⟩
  have hHclosed : IsClosed (H : Set G) := hH ▸ isClosed_closure
  let : CompactSpace H := isCompact_iff_compactSpace.1 hHclosed.isCompact
  let : SeparatelyContinuousMul H := IsInducing.separatelyContinuousMul H.subtype (by
    rw [H.coe_subtype]
    exact IsInducing.subtypeVal)
  have hclosure := closure_minimal hWeakSub (hWeakClosed.preimage (continuous_weak_eval A hA x))
  have hOrbitSub : range (fun a : H ↦ A a.1 x) ⊆ closure V := by
    rintro _ ⟨a, rfl⟩
    have ha : a.1 ∈ closure (M : Set G) := by
      change a.1 ∈ (M.topologicalClosure : Set G)
      rw [← hH]
      exact a.2
    obtain ⟨z, hz, he⟩ := hclosure ha
    change A a.1 x ∈ closure V
    rwa [← (toWeakSpace 𝕜 E).injective he]
  have hsep : TopologicalSpace.IsSeparable (range fun a : H ↦ A a.1 x) :=
    ((hMc.image _).isSeparable.span.closure).mono hOrbitSub
  have hcont := continuous_orbit_of_separable (A.comp H.subtype.toMulHom)
    (hA.comp continuous_subtype_val) hC (fun a ↦ hbound a) x hsep
  have hseq := (isCompact_range hcont).isSeqCompact
  have huH (n : ℕ) : u n ∈ range (fun a : H ↦ A a.1 x) := by
    have hn : g n ∈ H := by
      change g n ∈ (H : Set G)
      rw [hH]
      exact M.le_topologicalClosure (Submonoid.subset_closure (mem_range_self n))
    exact ⟨⟨g n, hn⟩, hg n⟩
  obtain ⟨y, ⟨a, rfl⟩, φ, hφ, huφ⟩ := hseq huH
  exact ⟨A a.1 x, mem_range_self a.1, φ, hφ, huφ⟩

end CompactGroup

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.ReversibleAction -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-! # Reversible orbits and the group ideal of a weak operator closure -/

section

open Filter Set Topology

namespace Mixing.JdLGBridge

section GroupIdeal

variable {S 𝕜 E : Type*} [Semigroup S] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {π : S →ₙ* (E →L[𝕜] E)} (K : GroupIdeal (weakOperatorClosure π))

/-- The group ideal acts by its ambient norm-continuous linear operators. -/
noncomputable def GroupIdeal.operatorAction : K.carrier →ₙ* (E →L[𝕜] E) :=
  (closureAction π).comp ⟨Subtype.val, fun _ _ ↦ rfl⟩

theorem GroupIdeal.continuous_wot_operatorAction :
    Continuous fun a ↦ ContinuousLinearMapWOT.ofCLM (K.operatorAction a) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem GroupIdeal.isCompact_normOrbit [CompleteSpace E] (hK : IsCompact K.carrier)
    (x : E) : IsCompact (Set.range fun a ↦ K.operatorAction a x) := by
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.1 hK
  let : SeparatelyContinuousMul K.carrier := IsInducing.separatelyContinuousMul
    (⟨Subtype.val, fun _ _ ↦ rfl⟩ : K.carrier →ₙ* weakOperatorClosure π)
    (IsInducing.subtypeVal (t := K.carrier))
  exact isCompact_normOrbit_of_wot K.operatorAction K.continuous_wot_operatorAction x

/-- Every reversible vector has norm-precompact orbit. This proves the
forward implication in Theorem 3.1 without a separability hypothesis. -/
theorem precompactOrbit_of_reversible [CompleteSpace E] (hπ : IsJdLGAdmissible π) (x : E)
    (hx : IsReversible (closureAction π) x) : HasPrecompactOrbit π x := by
  obtain ⟨K, hK⟩ := exists_groupIdeal_of_admissible hπ
  have hx' := (K.reversible_iff_fixed (closureAction π) x).1 hx
  have hsub : range (fun s ↦ π s x) ⊆ range (fun a ↦ K.operatorAction a x) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨K.groupRetraction (closureInclusion π s), ?_⟩
    change closureAction π (K.identity * closureInclusion π s) x = π s x
    rw [K.identity_mul_eq_mul_identity, map_mul]
    change closureAction π (closureInclusion π s) (K.projection (closureAction π) x) = π s x
    rw [hx']
    rfl
  have hcompact := K.isCompact_normOrbit hK x
  exact hcompact.of_isClosed_subset isClosed_closure (closure_minimal hsub hcompact.isClosed)

/-- The norm-precompact-orbit characterization under the separation hypothesis of
Theorem 3.1. -/
theorem reversible_iff_precompactOrbit_of_separated [CompleteSpace E]
    (hπ : IsJdLGAdmissible π)
    (hseparated : ∀ y : E, y ≠ 0 → HasPrecompactOrbit π y →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s : S, δ ≤ ‖π s y‖) (x : E) :
    IsReversible (closureAction π) x ↔ HasPrecompactOrbit π x :=
  ⟨precompactOrbit_of_reversible hπ x, reversible_of_precompactOrbit_of_separated hπ hseparated x⟩

end GroupIdeal

section Representations

variable {G 𝕜 E : Type*} [Group G] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

/-- Corollary 3.2. A unital group representation satisfies the norm-separation
hypothesis, since each operator has its represented inverse in the same
uniformly bounded family. -/
theorem group_reversible_iff_precompactOrbit (π : G →* (E →L[𝕜] E))
    (hπ : IsJdLGAdmissible π.toMulHom) (x : E) :
    IsReversible (closureAction π.toMulHom) x ↔ HasPrecompactOrbit π.toMulHom x := by
  apply reversible_iff_precompactOrbit_of_separated hπ
  let : CompactSpace (weakOperatorClosure π.toMulHom) := isCompact_iff_compactSpace.1 hπ.1
  obtain ⟨C, hC, hbound⟩ := exists_operatorBound_of_compact_wot
    (fun a ↦ closureAction π.toMulHom a) continuous_subtype_val
  intro y hy _
  refine ⟨‖y‖ / C, div_pos (norm_pos_iff.2 hy) hC, ?_⟩
  intro g
  apply (div_le_iff₀ hC).2
  have hB : ‖π g⁻¹‖ ≤ C := hbound (closureInclusion π.toMulHom g⁻¹)
  have hnorm : ‖π g⁻¹ (π g y)‖ ≤ C * ‖π g y‖ := (π g⁻¹).le_of_opNorm_le hB _
  have hinv : π g⁻¹ (π g y) = y := by
    change (π g⁻¹ * π g) y = y
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hinv, mul_comm] at hnorm
  exact hnorm

end Representations

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.ReversibleTopology -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/




/-! # Group operations on the compact operator ideal -/

section

open Filter Set Topology

namespace Mixing.JdLGBridge

section Orbits

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [SeparatelyContinuousMul G] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

/-- Weak and norm convergence agree on the compact norm orbit. -/
theorem continuous_normOrbit_of_wot (A : G →ₙ* (E →L[𝕜] E))
    (hA : Continuous fun a ↦ ContinuousLinearMapWOT.ofCLM (A a)) (x : E) :
    Continuous fun a ↦ A a x := by
  let orbit := range fun a ↦ A a x
  have hO : IsCompact orbit := isCompact_normOrbit_of_wot A hA x
  have hweak : Continuous fun a ↦ toWeakSpace 𝕜 E (A a x) :=
    WeakBilin.continuous_of_continuous_eval _ fun f ↦
      (ContinuousLinearMapWOT.continuous_dual_apply x f).comp hA
  apply continuous_iff_isClosed.2
  intro F hF
  have hc : IsClosed (toWeakSpace 𝕜 E '' (F ∩ orbit)) :=
    ((hO.inter_left hF).image (toWeakSpaceCLM 𝕜 E).continuous).isClosed
  convert hc.preimage hweak using 1
  ext a
  simp only [mem_preimage, mem_image, mem_inter_iff]
  exact ⟨fun h ↦ ⟨A a x, ⟨h, mem_range_self a⟩, rfl⟩,
    fun ⟨y, hy, hya⟩ ↦ (toWeakSpace 𝕜 E).injective hya ▸ hy.1⟩

end Orbits

section Evaluation

variable {X 𝕜 E : Type*} [TopologicalSpace X] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Uniformly bounded operators with continuous pointwise evaluation also
have continuous joint evaluation. -/
theorem continuous_apply_of_operatorBound (A : X → E →L[𝕜] E) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ a, ‖A a‖ ≤ C) (hnorm : ∀ x, Continuous fun a ↦ A a x) :
    Continuous fun p : X × E ↦ A p.1 p.2 := by
  apply continuous_iff_continuousAt.2
  intro p
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hfst : ∀ᶠ q : X × E in 𝓝 p, dist (A q.1 p.2) (A p.1 p.2) < ε / 2 :=
    Metric.tendsto_nhds.1 ((hnorm p.2).comp continuous_fst).continuousAt _ (by positivity)
  have hsnd : ∀ᶠ q : X × E in 𝓝 p, dist q.2 p.2 < ε / (2 * C) :=
    Metric.tendsto_nhds.1 continuous_snd.continuousAt _ (by positivity)
  filter_upwards [hfst, hsnd] with q hq₁ hq₂
  have hdist : dist (A q.1 q.2) (A q.1 p.2) ≤ C * dist q.2 p.2 := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (A q.1).le_of_opNorm_le (hbound q.1) _
  calc
    dist (A q.1 q.2) (A p.1 p.2) ≤
        dist (A q.1 q.2) (A q.1 p.2) + dist (A q.1 p.2) (A p.1 p.2) :=
      dist_triangle _ _ _
    _ ≤ C * dist q.2 p.2 + dist (A q.1 p.2) (A p.1 p.2) := add_le_add_left hdist _
    _ < C * (ε / (2 * C)) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hq₂ hC) hq₁
    _ = ε := by field_simp; ring

end Evaluation

section Inverse

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]

/-- Inversion is continuous in a compact Hausdorff group whose multiplication
is jointly continuous. Its graph projects bijectively onto the first factor. -/
theorem continuous_inv_of_compact_mul (hmul : Continuous fun p : G × G ↦ p.1 * p.2) :
    Continuous (fun a : G ↦ a⁻¹) := by
  let graph : Set (G × G) := {p | p.1 * p.2 = 1}
  have hgraph : IsClosed graph := isClosed_eq hmul continuous_const
  let : CompactSpace graph := isCompact_iff_compactSpace.1 hgraph.isCompact
  let e : graph ≃ G :=
    { toFun := fun p ↦ p.1.1
      invFun := fun a ↦ ⟨(a, a⁻¹), mul_inv_cancel a⟩
      left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
        apply Subtype.ext
        have hb : b = a⁻¹ := by
          calc
            b = a⁻¹ * (a * b) := by simp
            _ = a⁻¹ := by rw [show a * b = 1 from h, mul_one]
        exact Prod.ext rfl hb.symm
      right_inv := fun _ ↦ rfl }
  have he : Continuous e := continuous_subtype_val.fst
  exact continuous_subtype_val.snd.comp he.continuous_symm_of_equiv_compact_to_t2

end Inverse

section OperatorGroup

variable {S 𝕜 E : Type*} [Semigroup S] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {π : S →ₙ* (E →L[𝕜] E)} (K : GroupIdeal (weakOperatorClosure π))

theorem GroupIdeal.continuous_norm_eval (hK : IsCompact K.carrier) (x : E) :
    Continuous fun a ↦ K.operatorAction a x := by
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.1 hK
  let : SeparatelyContinuousMul K.carrier := IsInducing.separatelyContinuousMul
    (⟨Subtype.val, fun _ _ ↦ rfl⟩ : K.carrier →ₙ* weakOperatorClosure π)
    (IsInducing.subtypeVal (t := K.carrier))
  exact continuous_normOrbit_of_wot K.operatorAction K.continuous_wot_operatorAction x

/-- The compact group ideal of a weak operator semigroup has jointly continuous
group operations. This follows from norm continuity of its orbit maps. -/
theorem GroupIdeal.isTopologicalGroup_of_isCompact (hK : IsCompact K.carrier) :
    IsTopologicalGroup K.carrier := by
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.1 hK
  obtain ⟨C, hC, hbound⟩ := exists_operatorBound_of_compact_wot
    (fun a ↦ K.operatorAction a) K.continuous_wot_operatorAction
  have hA := K.continuous_norm_eval hK
  have happly := continuous_apply_of_operatorBound (fun a ↦ K.operatorAction a) hC hbound hA
  have hind : IsInducing (fun a : K.carrier ↦ (a.1.1 : E →WOT[𝕜] E)) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hm : Continuous fun p : K.carrier × K.carrier ↦ p.1 * p.2 := by
    apply hind.continuous_iff.2
    apply ContinuousLinearMapWOT.continuous_of_dual_apply_continuous
    intro x f
    have hc : Continuous fun p : K.carrier × K.carrier ↦
        K.operatorAction p.1 (K.operatorAction p.2 x) :=
      happly.comp (continuous_fst.prodMk ((hA x).comp continuous_snd))
    exact f.continuous.comp hc
  exact { continuous_mul := hm, continuous_inv := continuous_inv_of_compact_mul hm }

end OperatorGroup

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.ReversibleHaar -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-! # The invariant mean from the compact group ideal -/

section

open MeasureTheory Set
open scoped CompactlySupported

namespace Mixing.JdLGBridge

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Normalized Haar measure on a compact group is right invariant as well. -/
instance normalizedHaar_rightInvariant : (normalizedHaar G).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    let ν := (normalizedHaar G).map (· * g)
    have : IsProbabilityMeasure ν :=
      show IsProbabilityMeasure ((normalizedHaar G).map (· * g)) from inferInstance
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν (normalizedHaar G)

end Haar

section Mean

variable {U : Type*} [Semigroup U] [TopologicalSpace U] [CompactSpace U]
  {hleft : ∀ s : U, Continuous (s * ·)} {hright : ∀ s : U, Continuous (· * s)}

/-- Normalized Haar integration over a compact topological group ideal gives a
normalized positive functional invariant under every left and right translation. -/
theorem GroupIdeal.exists_biInvariantMean (K : GroupIdeal U) (hK : IsCompact K.carrier)
    (htop : IsTopologicalGroup K.carrier) :
    ∃ m : LeftInvariantContinuousMean hleft, m.IsRightInvariant hright := by
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.mp hK
  let : IsTopologicalGroup K.carrier := htop
  let : MeasurableSpace K.carrier := borel K.carrier
  let : BorelSpace K.carrier := ⟨rfl⟩
  let μ := normalizedHaar K.carrier
  have hintegrable (f : C_c(U, ℝ)) : Integrable (fun a : K.carrier ↦ f a.1) μ :=
    (f.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let integrate : C_c(U, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ a : K.carrier, f a.1 ∂μ
      map_add' := fun f g ↦ integral_add (hintegrable f) (hintegrable g)
      map_smul' := fun r f ↦ integral_smul r (fun a : K.carrier ↦ f a.1)
      monotone' := fun f g h ↦ integral_mono (hintegrable f) (hintegrable g) (fun a ↦ h a.1) }
  have hleftIntegral (s : U) (f : C_c(U, ℝ)) :
      (∫ a : K.carrier, f (s * a.1) ∂μ) = ∫ a : K.carrier, f a.1 ∂μ := by
    let b : K.carrier := ⟨s * K.identity, K.mul_mem_left s K.identity_mem⟩
    have h (a : K.carrier) : s * a.1 = (b * a).1 := by
      change s * a.1 = (s * K.identity) * a.1
      rw [mul_assoc, K.identity_mul a.2]
    simp_rw [h]
    exact integral_mul_left_eq_self (μ := μ) (fun a : K.carrier ↦ f a.1) b
  have hrightIntegral (s : U) (f : C_c(U, ℝ)) :
      (∫ a : K.carrier, f (a.1 * s) ∂μ) = ∫ a : K.carrier, f a.1 ∂μ := by
    let b : K.carrier := ⟨K.identity * s, K.mul_mem_right K.identity_mem s⟩
    have h (a : K.carrier) : a.1 * s = (a * b).1 := by
      change a.1 * s = a.1 * (K.identity * s)
      rw [← mul_assoc, K.mul_identity a.2]
    simp_rw [h]
    exact integral_mul_right_eq_self (μ := μ) (fun a : K.carrier ↦ f a.1) b
  refine ⟨⟨integrate, ?_, hleftIntegral⟩, hrightIntegral⟩
  change (∫ _ : K.carrier, (1 : ℝ) ∂μ) = 1
  simp

end Mean

section OperatorClosure

variable {S 𝕜 E : Type*} [Semigroup S] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  (π : S →ₙ* (E →L[𝕜] E))
  [CompactSpace (weakOperatorClosure π)] [MeasurableSpace (weakOperatorClosure π)]
  [BorelSpace (weakOperatorClosure π)]

/-- Theorem 1.1. A weakly compact operator semigroup has a unique minimal idempotent
if and only if its continuous functions admit a bi-invariant mean. The mean is
represented by its real positive functional. -/
theorem existsUnique_minimalIdempotent_iff_exists_biInvariantMean :
    (∃! e : weakOperatorClosure π, IsMinimalIdempotent e) ↔
    (∃ m : LeftInvariantContinuousMean
        (fun s : weakOperatorClosure π ↦ continuous_const_mul s),
      m.IsRightInvariant (fun s ↦ continuous_mul_const s)) := by
  constructor
  · intro h
    obtain ⟨K, hK⟩ := exists_compact_groupIdeal_of_existsUnique_minimalIdempotent
      continuous_mul_const h
    exact K.exists_biInvariantMean hK (K.isTopologicalGroup_of_isCompact hK)
  · rintro ⟨m, hm⟩
    exact m.existsUnique_minimalIdempotent_of_biInvariant hm

end OperatorClosure

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.FolnerCriteria -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/
/- Adapted for the four-witness certificate: qualify measure evaluation lemmas
   for the pinned mathlib revision. -/









/-!
# Stability from left Følner averages

A family of averaging probabilities is left Følner when the normalized
integrals are asymptotically invariant uniformly over measurable tests
bounded by one. This test formulation uses the total-variation norm.
-/

section

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal Topology

namespace Mixing.JdLGBridge

section Averaging

variable {S I : Type*} [Semigroup S] [MeasurableSpace S]

/-- The left Følner total-variation condition for probability averages. -/
def LeftFolnerProbabilities (ν : I → Measure S) (l : Filter I) : Prop :=
  ∀ s : S, ∀ ε > 0, ∀ᶠ n in l, ∀ g : S → ℝ, Measurable g →
    (∀ t, ‖g t‖ ≤ 1) →
    ‖(∫ t, g (s * t) ∂ν n) - ∫ t, g t ∂ν n‖ < ε

/-- Normalized restriction to a Følner block. -/
noncomputable def normalizedRestrictedMeasure (measure : Measure S) (F : Set S) : Measure S :=
  (measure F)⁻¹ • measure.restrict F

omit [Semigroup S] in
theorem normalizedRestrictedMeasure_probability (measure : Measure S) {F : Set S}
    (hF₀ : measure F ≠ 0) (hFtop : measure F ≠ ∞) :
    IsProbabilityMeasure (normalizedRestrictedMeasure measure F) := by
  constructor
  simp only [normalizedRestrictedMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel hF₀ hFtop]

omit [Semigroup S] in
theorem normalizedRestrictedMeasure_compl (measure : Measure S) {F : Set S}
    (hF : MeasurableSet F) : normalizedRestrictedMeasure measure F Fᶜ = 0 := by
  rw [normalizedRestrictedMeasure, Measure.smul_apply, Measure.restrict_apply hF.compl, compl_inter_self,
    measure_empty, smul_zero]

omit [Semigroup S] in
/-- If the measures of the averaging blocks grow without bound, every
fixed measurable set of finite measure has asymptotic mass zero. -/
theorem normalizedRestrictedMeasure_real_tendsto_zero (measure : Measure S) (F : I → Set S)
    {l : Filter I} (hF : Tendsto (fun n ↦ measure (F n)) l (𝓝 ∞))
    {C : Set S} (hCm : MeasurableSet C) (hC : measure C ≠ ∞) :
    Tendsto (fun n ↦ (normalizedRestrictedMeasure measure (F n)).real C) l (𝓝 0) := by
  have hi : Tendsto (fun n ↦ (measure (F n))⁻¹) l (𝓝 0) := by
    simpa only [one_div, ENNReal.inv_top] using
      (ENNReal.Tendsto.const_div (a := 1) hF (Or.inr ENNReal.one_ne_top))
  have hr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hi
  rw [ENNReal.toReal_zero] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_mul] using hr.mul_const (measure.real C))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  exact Eventually.of_forall fun n ↦ by
    rw [Measure.real, normalizedRestrictedMeasure, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, Measure.restrict_apply hCm]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hC (measure_mono inter_subset_left)) ENNReal.toReal_nonneg

variable {T : Type*} [Semigroup T] [TopologicalSpace T] [SeparatelyContinuousMul T]
  [CompactSpace T] [T2Space T] [MeasurableSpace T] [BorelSpace T]
  (i : S →ₙ* T) (hi : Measurable i)
  (ν : I → Measure S) (hprob : ∀ n, IsProbabilityMeasure (ν n))
  {l : Filter I}

omit [T2Space T] in
include hi in
theorem LeftFolnerProbabilities.tendsto_defect (hν : LeftFolnerProbabilities ν l)
    (s : S) (f : C_c(T, ℝ)) :
    Tendsto (fun n ↦ continuousTestIntegral (fun n ↦ (ν n).map i) n
        (compactRealFunction (f ∘ (i s * ·)) (f.continuous.comp (continuous_const_mul (i s)))) -
        continuousTestIntegral (fun n ↦ (ν n).map i) n f) l (𝓝 0) := by
  let C := ‖f.toContinuousMap‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  let g : S → ℝ := fun t ↦ C⁻¹ * f (i t)
  have hgbound (t : S) : ‖g t‖ ≤ 1 := by
    change ‖C⁻¹ * f (i t)‖ ≤ 1
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le), ← div_eq_inv_mul,
      div_le_one hC]
    exact (f.toContinuousMap.norm_coe_le_norm (i t)).trans (le_add_of_nonneg_right zero_le_one)
  have hgm : Measurable g := measurable_const.mul (f.continuous.measurable.comp hi)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hν s (ε / C) (div_pos hε hC)] with n hn
  have hs := hn g hgm hgbound
  let F := compactRealFunction (f ∘ (i s * ·)) (f.continuous.comp (continuous_const_mul (i s)))
  have hpre (j : C_c(T, ℝ)) :
      continuousTestIntegral (fun n ↦ (ν n).map i) n j = ∫ t, j (i t) ∂ν n :=
    integral_map hi.aemeasurable j.continuous.aestronglyMeasurable
  have he :
      (∫ t, g (s * t) ∂ν n) - ∫ t, g t ∂ν n =
        C⁻¹ * (continuousTestIntegral (fun n ↦ (ν n).map i) n F -
          continuousTestIntegral (fun n ↦ (ν n).map i) n f) := by
    simp only [hpre]
    change ((∫ t, C⁻¹ * f (i (s * t)) ∂ν n) - ∫ t, C⁻¹ * f (i t) ∂ν n) =
      C⁻¹ * ((∫ t, f (i s * i t) ∂ν n) - ∫ t, f (i t) ∂ν n)
    simp only [map_mul i, integral_const_mul, mul_sub]
  rw [he, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le), ← div_eq_inv_mul,
    div_lt_div_iff_of_pos_right hC] at hs
  rwa [dist_zero_right]

include hi hprob in
/-- Continuous test averages of a left Følner family converge to normalized
Haar integration on the group ideal of any compact host. -/
theorem LeftFolnerProbabilities.tendsto_integral (hd : DenseRange i)
    (hν : LeftFolnerProbabilities ν l) (K : GroupIdeal T)
    [CompactSpace K.carrier] [IsTopologicalGroup K.carrier]
    [MeasurableSpace K.carrier] [BorelSpace K.carrier] (f : C_c(T, ℝ)) :
    Tendsto (fun n ↦ ∫ t, f (i t) ∂ν n) l
      (𝓝 (∫ g : K.carrier, f g ∂normalizedHaar K.carrier)) := by
  have h := tendsto_testIntegral_of_left_asymptoticInvariant (fun n ↦ (ν n).map i)
    (fun n ↦ by
      let : IsProbabilityMeasure (ν n) := hprob n
      exact (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).2 inferInstance)
    l i hd K (fun s f ↦ hν.tendsto_defect i hi ν s f) f
  have hpre (n : I) :
      continuousTestIntegral (fun n ↦ (ν n).map i) n f = ∫ t, f (i t) ∂ν n :=
    integral_map hi.aemeasurable f.continuous.aestronglyMeasurable
  simpa only [hpre] using h

end Averaging

section Operator

variable {S E I : Type*} [Semigroup S] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (π : S →ₙ* (E →L[ℂ] E))
  [CompactSpace (weakOperatorClosure π)] [MeasurableSpace (weakOperatorClosure π)]
  [BorelSpace (weakOperatorClosure π)]
  (hπ : Measurable (closureInclusion π))
  (ν : I → Measure S) (hprob : ∀ n, IsProbabilityMeasure (ν n))
  {l : Filter I} [l.NeBot]

include hπ hprob

/-- Theorem 4.2(i) and (v), for normalized probabilities of a left
Følner family. Every fixed positive exponent gives the same criterion. -/
theorem stable_iff_folnerCoefficientMoments (hν : LeftFolnerProbabilities ν l)
    (hadm : IsJdLGAdmissible π) (x : E) (p : ℝ) (hp : 0 < p) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ f : StrongDual ℂ E, Tendsto (fun n ↦ ∫ s, ‖f (π s x)‖ ^ p ∂ν n) l (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_groupIdeal_of_admissible hadm
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K.carrier := borel K.carrier
  let : BorelSpace K.carrier := ⟨rfl⟩
  let : IsTopologicalGroup K.carrier := K.isTopologicalGroup_of_isCompact hK
  obtain ⟨m, _⟩ := K.exists_biInvariantMean hK (K.isTopologicalGroup_of_isCompact hK)
    (hleft := continuous_leftTranslate_weakOperatorClosure π)
    (hright := fun t ↦ continuous_mul_const t)
  let j : K.carrier →ₙ* weakOperatorClosure π := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  have habsorb (t : weakOperatorClosure π) : ∃ g : K.carrier, j g = j 1 * t :=
    ⟨⟨K.identity * t, K.mul_mem_right K.identity_mem t⟩, rfl⟩
  have hlim (f : StrongDual ℂ E) :
      Tendsto (fun n ↦ ∫ s, ‖f (π s x)‖ ^ p ∂ν n) l
        (𝓝 (compactCoefficientMoment m (closureAction π) x f
          (continuous_closureAction_coefficient π x f) p hp)) := by
    let F := compactRealFunction (fun t ↦ ‖f (closureAction π t x)‖ ^ p)
      ((continuous_closureAction_coefficient π x f).norm.rpow_const (fun _ ↦ Or.inr hp.le))
    have h := hν.tendsto_integral (closureInclusion π) hπ ν hprob
      (denseRange_closureInclusion π) K F
    have hEq := m.apply_eq_groupIdealHaar j continuous_subtype_val Subtype.val_injective habsorb F
    change Tendsto (fun n ↦ ∫ s, F (closureInclusion π s) ∂ν n) l (𝓝 (m.functional F))
    rw [hEq]
    exact h
  rw [stable_iff_zero_mem_weakOrbitClosure hadm.1]
  have hc := weakOrbitClosure_iff_compactMeanMoments π K m x
  constructor
  · intro h f
    exact (hc.1.mp h p hp f) ▸ hlim f
  · intro h
    exact hc.2.mpr ⟨p, hp, fun f ↦ tendsto_nhds_unique (hlim f) (h f)⟩

omit [l.NeBot] in
/-- Almost weak stability makes every weak neighborhood return set have
asymptotic mass one along left Følner probabilities. -/
theorem folnerWeakReturns_of_stable (hν : LeftFolnerProbabilities ν l)
    (hadm : IsJdLGAdmissible π) {x : E} (hx : IsAlmostWeaklyStable (closureAction π) x)
    (U : Set (WeakSpace ℂ E)) (hU : IsOpen U) (h0 : 0 ∈ U) :
    Tendsto (fun n ↦ (ν n).real ((fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U)) l (𝓝 1) := by
  obtain ⟨K, hK⟩ := exists_groupIdeal_of_admissible hadm
  let : CompactSpace K.carrier := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K.carrier := borel K.carrier
  let : BorelSpace K.carrier := ⟨rfl⟩
  let : IsTopologicalGroup K.carrier := K.isTopologicalGroup_of_isCompact hK
  let V := (fun t ↦ toWeakSpace ℂ E (closureAction π t x)) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_weakOrbit_closureAction π x)
  have hdisj : _root_.Disjoint K.carrier Vᶜ := by
    apply disjoint_left.2
    intro t ht hnot
    have ht0 : closureAction π t x = 0 := by
      have htK := K.mul_identity ht
      have hx0 := (K.stable_iff_projection_eq_zero (closureAction π) x).mp hx
      change closureAction π K.identity x = 0 at hx0
      rw [← htK, map_mul]
      change closureAction π t (closureAction π K.identity x) = 0
      rw [hx0, map_zero]
    exact hnot (show toWeakSpace ℂ E (closureAction π t x) ∈ U from by
      rw [ht0, map_zero]; exact h0)
  obtain ⟨F, hFzero, hFone, hFIcc⟩ :=
    exists_continuous_zero_one_of_isClosed hK.isClosed hV.isClosed_compl hdisj
  let f := compactRealFunction F F.continuous
  have hlim := hν.tendsto_integral (closureInclusion π) hπ ν hprob
    (denseRange_closureInclusion π) K f
  have hzero : (∫ g : K.carrier, f g ∂normalizedHaar K.carrier) = 0 :=
    integral_eq_const (ae_of_all _ fun g ↦ hFzero g.property)
  rw [hzero] at hlim
  let A := (fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U
  have hA : MeasurableSet A := measurableSet_weakReturn π hπ x hU
  have hbad : Tendsto (fun n ↦ (ν n).real Aᶜ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    exact Eventually.of_forall fun n ↦ by
      let : IsProbabilityMeasure (ν n) := hprob n
      rw [← integral_indicator_one hA.compl]
      apply integral_mono
      · exact (integrable_const (1 : ℝ)).indicator hA.compl
      · exact Integrable.of_bound (F.continuous.measurable.comp hπ).aestronglyMeasurable 1
          (ae_of_all _ fun s ↦ by
            change ‖F (closureInclusion π s)‖ ≤ 1
            rw [Real.norm_of_nonneg (hFIcc (closureInclusion π s)).1]
            exact (hFIcc (closureInclusion π s)).2)
      · intro s
        by_cases hs : s ∈ Aᶜ
        · rw [indicator_of_mem hs]
          exact (hFone (show closureInclusion π s ∈ Vᶜ from hs)).symm.le
        · rw [indicator_of_notMem hs]
          exact (hFIcc (closureInclusion π s)).1
  have hm (n : I) : (ν n).real A = 1 - (ν n).real Aᶜ := by
    let : IsProbabilityMeasure (ν n) := hprob n
    rw [probReal_compl_eq_one_sub hA, sub_sub_cancel]
  have h1 : Tendsto (fun _ : I ↦ (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have hdiff := h1.sub hbad
  simp only [sub_zero] at hdiff
  exact hdiff.congr' (Eventually.of_forall fun n ↦ (hm n).symm)

/-- Theorem 4.2(i) and (vi), using full probability on each weak return
set. The converse uses the complement of the closed weak orbit. -/
theorem stable_iff_folnerWeakReturns (hν : LeftFolnerProbabilities ν l)
    (hadm : IsJdLGAdmissible π) (x : E) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ U : Set (WeakSpace ℂ E), IsOpen U → 0 ∈ U →
        Tendsto (fun n ↦ (ν n).real ((fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U)) l (𝓝 1) := by
  refine ⟨folnerWeakReturns_of_stable π hπ ν hprob hν hadm, fun h ↦ ?_⟩
  rw [stable_iff_zero_mem_weakOrbitClosure hadm.1]
  by_contra hx
  let U := (closure (range fun s ↦ toWeakSpace ℂ E (π s x)))ᶜ
  have hu : (fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U = ∅ := by
    ext s
    exact ⟨fun hNo ↦ (hNo (subset_closure ⟨s, rfl⟩)).elim, fun hs ↦ hs.elim⟩
  have hlim := h U isClosed_closure.isOpen_compl hx
  rw [hu] at hlim
  have hlim₀ : Tendsto (fun n ↦ (ν n).real (∅ : Set S)) l (𝓝 0) := by
    simp only [measureReal_empty]
    exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hlim₀ hlim)

end Operator

section LowerFolnerDensity

variable {S E A : Type*} {I : A → Type*} [Nonempty A]
  [Semigroup S] [MeasurableSpace S] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (π : S →ₙ* (E →L[ℂ] E))
  [CompactSpace (weakOperatorClosure π)] [MeasurableSpace (weakOperatorClosure π)]
  [BorelSpace (weakOperatorClosure π)]

/-- Theorem 4.2(i) and (vii), with lower density given by the infimum
of the liminf densities along a nonempty family of left Følner nets. The
index type and filter may vary between nets. -/
theorem stable_iff_lowerFolnerDensityWeakReturns (hπ : Measurable (closureInclusion π))
    (hadm : IsJdLGAdmissible π) (x : E) (ν : ∀ a : A, I a → Measure S)
    (l : ∀ a, Filter (I a)) (hl : ∀ a, NeBot (l a))
    (hp : ∀ a n, IsProbabilityMeasure (ν a n))
    (hf : ∀ a, LeftFolnerProbabilities (ν a) (l a)) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ U : Set (WeakSpace ℂ E), IsOpen U → 0 ∈ U →
        sInf (range fun a : A ↦ liminf
          (fun n ↦ (ν a n).real ((fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U)) (l a)) = 1 := by
  constructor
  · intro hx U hU h0
    have ht (a : A) : liminf
        (fun n ↦ (ν a n).real ((fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U)) (l a) = 1 := by
      let : NeBot (l a) := hl a
      exact (folnerWeakReturns_of_stable π hπ (ν a) (hp a) (hf a) hadm hx U hU h0).liminf_eq
    simp only [ht, range_const, csInf_singleton]
  · intro h
    rw [stable_iff_zero_mem_weakOrbitClosure hadm.1]
    by_contra hx
    let U := (closure (range fun s ↦ toWeakSpace ℂ E (π s x)))ᶜ
    have hu : (fun s ↦ toWeakSpace ℂ E (π s x)) ⁻¹' U = ∅ := by
      ext s
      exact ⟨fun hNo ↦ (hNo (subset_closure ⟨s, rfl⟩)).elim, fun hs ↦ hs.elim⟩
    have ht (a : A) : liminf (fun n ↦ (ν a n).real (∅ : Set S)) (l a) = 0 := by
      let : NeBot (l a) := hl a
      simp only [measureReal_empty, liminf_const]
    have hno := h U isClosed_closure.isOpen_compl hx
    simp only [hu, ht, range_const, csInf_singleton] at hno
    exact zero_ne_one hno

end LowerFolnerDensity

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.FolnerMeasuredMeans -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/
/- Adapted for the four-witness certificate: use enorm_ae_le_eLpNormEssSup
   for the pinned mathlib revision. -/






/-!
# Invariant means generated by Følner averages

A limit along an ultrafilter extending the averaging filter is a positive
normalized linear functional on real L∞. Nonsingularity allows each
translation test to use a bounded measurable representative. The same
construction realizes the upper and lower density of a fixed measurable
set along the averaging net as values of invariant means.
-/

section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Mixing.JdLGBridge

variable {S I : Type*} [MeasurableSpace S] {μ : Measure S}

private theorem exists_ae_norm_bound {f : S → ℝ} (hf : MemLp f ∞ μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ s ∂μ, ‖f s‖ ≤ C := by
  refine ⟨max 1 (eLpNorm f ∞ μ).toReal, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with s hs
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hs
  exact (by simpa using (ENNReal.toReal_mono hf.eLpNorm_ne_top hs).trans (le_max_right ..))

private theorem memLp_top_integrable_of_ac {f : S → ℝ} (hf : MemLp f ∞ μ)
    {ν : Measure S} [IsFiniteMeasure ν] (hac : ν ≪ μ) : Integrable f ν := by
  obtain ⟨C, _, hb⟩ := exists_ae_norm_bound hf
  exact (integrable_const C).mono' (hf.aestronglyMeasurable.mono_ac hac)
    (hb.filter_mono hac.ae_le)

private theorem exists_integral_limit (ν : I → Measure S)
    (hp : ∀ i, IsProbabilityMeasure (ν i)) (hac : ∀ i, ν i ≪ μ)
    (q : Ultrafilter I) {f : S → ℝ} (hf : MemLp f ∞ μ) :
    ∃ a : ℝ, Tendsto (fun i ↦ ∫ s, f s ∂ν i) (q : Filter I) (𝓝 a) := by
  obtain ⟨C, _, hC⟩ := exists_ae_norm_bound hf
  have hb (i : I) : ‖∫ s, f s ∂ν i‖ ≤ C := by
    let : IsProbabilityMeasure (ν i) := hp i
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (hC.filter_mono (hac i).ae_le)
  have hmem : Metric.closedBall (0 : ℝ) C ∈ q.map (fun i ↦ ∫ s, f s ∂ν i) := by
    change ∀ᶠ i in (q : Filter I), (∫ s, f s ∂ν i) ∈ Metric.closedBall 0 C
    exact Eventually.of_forall fun i ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hb i
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : ℝ) C).ultrafilter_le_nhds' _ hmem
  exact ⟨a, ha⟩

/-- Taking an ultrafilter limit of probability integrals defines a genuine
mean on L∞ of the base measure, provided the probabilities are absolutely
continuous with respect to that measure. -/
theorem exists_measuredMean_of_probability_ultrafilter (ν : I → Measure S)
    (hp : ∀ i, IsProbabilityMeasure (ν i)) (hac : ∀ i, ν i ≪ μ) (q : Ultrafilter I) :
    ∃ m : MeasuredMean μ, ∀ (f : S → ℝ) (hf : MemLp f ∞ μ),
      Tendsto (fun i ↦ ∫ s, f s ∂ν i) (q : Filter I) (𝓝 (m.value f hf)) := by
  let a := fun f : Lp ℝ ∞ μ ↦ (exists_integral_limit ν hp hac q (Lp.memLp f)).choose
  have ha (f : Lp ℝ ∞ μ) : Tendsto (fun i ↦ ∫ s, f s ∂ν i) (q : Filter I) (𝓝 (a f)) :=
    (exists_integral_limit ν hp hac q (Lp.memLp f)).choose_spec
  have hInt (i : I) (f : Lp ℝ ∞ μ) : Integrable (⇑f) (ν i) := by
    let : IsProbabilityMeasure (ν i) := hp i
    exact memLp_top_integrable_of_ac (Lp.memLp f) (hac i)
  let Φ : Lp ℝ ∞ μ →ₗ[ℝ] ℝ :=
    { toFun := a
      map_add' f g := by
        apply tendsto_nhds_unique (ha (f + g))
        apply ((ha f).add (ha g)).congr'
        exact Eventually.of_forall fun i ↦ by
          change (∫ s, f s ∂ν i) + (∫ s, g s ∂ν i) = ∫ s, (f + g) s ∂ν i
          rw [integral_congr_ae ((Lp.coeFn_add f g).filter_mono (hac i).ae_le)]
          exact (integral_add (hInt i f) (hInt i g)).symm
      map_smul' c f := by
        change a (c • f) = c * a f
        apply tendsto_nhds_unique (ha (c • f))
        apply ((ha f).const_mul c).congr'
        exact Eventually.of_forall fun i ↦ by
          change c * (∫ s, f s ∂ν i) = ∫ s, (c • f) s ∂ν i
          rw [integral_congr_ae ((Lp.coeFn_smul c f).filter_mono (hac i).ae_le)]
          exact (integral_const_mul c (⇑f)).symm }
  let m : MeasuredMean μ :=
    { functional := Φ
      monotone' f g h := by
        apply le_of_tendsto_of_tendsto' (ha f) (ha g)
        exact fun i ↦ integral_mono_ae (hInt i f) (hInt i g) (h.filter_mono (hac i).ae_le)
      unit' := by
        let z := (memLp_top_constant (μ := μ) 1).toLp (fun _ ↦ 1)
        change a z = 1
        apply tendsto_nhds_unique (ha z)
        apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
        exact Eventually.of_forall fun i ↦ by
          let : IsProbabilityMeasure (ν i) := hp i
          exact (integral_eq_const ((MemLp.coeFn_toLp (memLp_top_constant 1)).filter_mono
            (hac i).ae_le)).symm }
  refine ⟨m, fun f hf ↦ (ha (hf.toLp f)).congr' ?_⟩
  exact Eventually.of_forall fun i ↦ integral_congr_ae (hf.coeFn_toLp.filter_mono (hac i).ae_le)

/-- Nonsingular composition preserves essential boundedness and the
almost-everywhere class of the translated representative. -/
theorem memLp_top_comp_nonsingular {f : S → ℝ} (hf : MemLp f ∞ μ)
    {t : S → S} (ht : QuasiMeasurePreserving t μ μ) : MemLp (f ∘ t) ∞ μ := by
  obtain ⟨C, _, hb⟩ := exists_ae_norm_bound hf
  exact memLp_top_of_bound (hf.aestronglyMeasurable.comp_quasiMeasurePreserving ht) C (ht.ae hb)

private theorem exists_measurable_bounded_representative {f : S → ℝ} (hf : MemLp f ∞ μ) :
    ∃ g : S → ℝ, Measurable g ∧ f =ᵐ[μ] g ∧ ∃ C : ℝ, 0 < C ∧ ∀ s, ‖g s‖ ≤ C := by
  classical
  obtain ⟨C, hC, hb⟩ := exists_ae_norm_bound hf
  let h := hf.aestronglyMeasurable.aemeasurable
  let g (s : S) := min (max (-C) (h.mk f s)) C
  have hm : Measurable g := (measurable_const.max h.measurable_mk).min measurable_const
  refine ⟨g, hm, ?_, C, hC, ?_⟩
  · filter_upwards [hb, h.ae_eq_mk] with s hs he
    rw [Real.norm_eq_abs, abs_le] at hs
    show f s = g s
    dsimp only [g]
    rw [← he, max_eq_right hs.1, min_eq_left hs.2]
  · intro s
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min (le_max_left ..) (by linarith), min_le_right ..⟩

/-- The total-variation defect against measurable tests of norm at most one
also bounds the asymptotic defect against any essentially bounded function,
when the underlying translation is nonsingular. -/
theorem tendsto_integral_translate_defect_of_nonsingular
    (ν : I → Measure S) (hac : ∀ i, ν i ≪ μ) {l : Filter I}
    {t : S → S} (ht : QuasiMeasurePreserving t μ μ)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ g : S → ℝ, Measurable g → (∀ s, ‖g s‖ ≤ 1) →
      ‖(∫ s, g (t s) ∂ν i) - ∫ s, g s ∂ν i‖ < ε)
    {f : S → ℝ} (hf : MemLp f ∞ μ) :
    Tendsto (fun i ↦ (∫ s, f (t s) ∂ν i) - ∫ s, f s ∂ν i) l (𝓝 0) := by
  obtain ⟨g, hgm, hfg, C, hC, hb⟩ := exists_measurable_bounded_representative hf
  have hpre : ∀ s, ‖g s / C‖ ≤ 1 := by
    intro s
    simpa only [norm_div, Real.norm_of_nonneg hC.le, div_le_iff₀ hC, one_mul] using hb s
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [h (ε / C) (div_pos hε hC)] with i hi
  have htfg := (ht.ae_eq_comp hfg).filter_mono (hac i).ae_le
  have hg := hi (fun s ↦ g s / C) (hgm.div_const C) hpre
  rw [integral_div, integral_div, ← sub_div, norm_div, Real.norm_of_nonneg hC.le,
    div_lt_div_iff_of_pos_right hC] at hg
  rw [dist_zero_right, integral_congr_ae (hfg.filter_mono (hac i).ae_le)]
  have he : (∫ s, f (t s) ∂ν i) = ∫ s, g (t s) ∂ν i := integral_congr_ae htfg
  rwa [he]

/-- A mean is generated by a net of probabilities if some ultrafilter
extending its index filter gives simultaneous convergence on all L∞ tests. -/
def MeasuredMean.IsGeneratedBy (m : MeasuredMean μ) (ν : I → Measure S) (l : Filter I) : Prop :=
  ∃ q : Ultrafilter I, (q : Filter I) ≤ l ∧ ∀ (f : S → ℝ) (hf : MemLp f ∞ μ),
    Tendsto (fun i ↦ ∫ s, f s ∂ν i) (q : Filter I) (𝓝 (m.value f hf))

theorem MeasuredMean.IsGeneratedBy.translate_value {m : MeasuredMean μ}
    {ν : I → Measure S} {l : Filter I} (hm : m.IsGeneratedBy ν l) (hac : ∀ i, ν i ≪ μ)
    {t : S → S} (ht : QuasiMeasurePreserving t μ μ)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ g : S → ℝ, Measurable g → (∀ s, ‖g s‖ ≤ 1) →
      ‖(∫ s, g (t s) ∂ν i) - ∫ s, g s ∂ν i‖ < ε)
    {f : S → ℝ} (hf : MemLp f ∞ μ) (hft : MemLp (f ∘ t) ∞ μ) :
    m.value (f ∘ t) hft = m.value f hf := by
  obtain ⟨q, hq, hlim⟩ := hm
  have hdiff := (tendsto_integral_translate_defect_of_nonsingular ν hac ht h hf).mono_left hq
  exact sub_eq_zero.1 (tendsto_nhds_unique ((hlim _ hft).sub (hlim _ hf)) hdiff)

variable [Semigroup S]

/-- Right-translation analogue of the left Følner probability condition. -/
def RightFolnerProbabilities (ν : I → Measure S) (l : Filter I) : Prop :=
  ∀ s : S, ∀ ε > 0, ∀ᶠ i in l, ∀ g : S → ℝ, Measurable g →
    (∀ t, ‖g t‖ ≤ 1) → ‖(∫ t, g (t * s) ∂ν i) - ∫ t, g t ∂ν i‖ < ε

/-- Every measured mean generated by a left Følner net is left invariant. -/
theorem MeasuredMean.IsGeneratedBy.leftInvariant {m : MeasuredMean μ}
    {ν : I → Measure S} {l : Filter I} (hm : m.IsGeneratedBy ν l) (hac : ∀ i, ν i ≪ μ)
    (hns : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ) (hν : LeftFolnerProbabilities ν l) :
    m.IsLeftInvariant := by
  intro s f hf hft
  exact hm.translate_value hac (hns s) (hν s) hf hft

/-- Every measured mean generated by a right Følner net is right invariant. -/
theorem MeasuredMean.IsGeneratedBy.rightInvariant {m : MeasuredMean μ}
    {ν : I → Measure S} {l : Filter I} (hm : m.IsGeneratedBy ν l) (hac : ∀ i, ν i ≪ μ)
    (hns : ∀ s : S, QuasiMeasurePreserving (· * s) μ μ) (hν : RightFolnerProbabilities ν l) :
    m.IsRightInvariant := by
  intro s f hf hft
  exact hm.translate_value hac (hns s) (hν s) hf hft

omit [Semigroup S] in
/-- Normalized restrictions are absolutely continuous with respect to the underlying measure. -/
theorem normalizedRestrictedMeasure_absolutelyContinuous (μ : Measure S) (F : Set S) :
    normalizedRestrictedMeasure μ F ≪ μ :=
  Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict

omit [Semigroup S] in
/-- Integration against the normalized restriction is the normalized
block integral used to generate a mean in Section 2.3. -/
theorem normalizedRestrictedMeasure_integral_eq_div (μ : Measure S)
    (F : Set S) (f : S → ℝ) :
    (∫ s, f s ∂normalizedRestrictedMeasure μ F) = (∫ s in F, f s ∂μ) / μ.real F := by
  rw [normalizedRestrictedMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    div_eq_mul_inv, Measure.real, mul_comm]

/-- The normalized restrictions of a left Følner net of blocks of positive,
finite measure generate left-invariant means on L∞ of the measured semigroup. -/
theorem exists_measuredLeftInvariantMean_of_folnerBlocks (μ : Measure S)
    (F : I → Set S) (hpos : ∀ i, μ (F i) ≠ 0) (hfin : ∀ i, μ (F i) ≠ ∞)
    {l : Filter I} [NeBot l] (hns : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ)
    (hν : LeftFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l) :
    ∃ m : MeasuredMean μ, m.IsLeftInvariant ∧
      m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l := by
  obtain ⟨q, hq⟩ := Filter.exists_ultrafilter_le l
  obtain ⟨m, hm⟩ := exists_measuredMean_of_probability_ultrafilter
    (fun i ↦ normalizedRestrictedMeasure μ (F i))
    (fun i ↦ normalizedRestrictedMeasure_probability μ (hpos i) (hfin i))
    (fun i ↦ normalizedRestrictedMeasure_absolutelyContinuous μ (F i)) q
  have hgen : m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l := ⟨q, hq, hm⟩
  exact ⟨m, hgen.leftInvariant (fun i ↦ normalizedRestrictedMeasure_absolutelyContinuous μ (F i))
    hns hν, hgen⟩

/-- Right Følner blocks likewise generate right-invariant means. -/
theorem exists_measuredRightInvariantMean_of_folnerBlocks (μ : Measure S)
    (F : I → Set S) (hpos : ∀ i, μ (F i) ≠ 0) (hfin : ∀ i, μ (F i) ≠ ∞)
    {l : Filter I} [NeBot l] (hns : ∀ s : S, QuasiMeasurePreserving (· * s) μ μ)
    (hν : RightFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l) :
    ∃ m : MeasuredMean μ, m.IsRightInvariant ∧
      m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l := by
  obtain ⟨q, hq⟩ := Filter.exists_ultrafilter_le l
  obtain ⟨m, hm⟩ := exists_measuredMean_of_probability_ultrafilter
    (fun i ↦ normalizedRestrictedMeasure μ (F i))
    (fun i ↦ normalizedRestrictedMeasure_probability μ (hpos i) (hfin i))
    (fun i ↦ normalizedRestrictedMeasure_absolutelyContinuous μ (F i)) q
  have hgen : m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l := ⟨q, hq, hm⟩
  exact ⟨m, hgen.rightInvariant (fun i ↦ normalizedRestrictedMeasure_absolutelyContinuous μ
    (F i)) hns hν, hgen⟩

/-- The same limit is bi-invariant when the blocks are two-sided Følner
and both translations preserve null sets under preimages. -/
theorem exists_measuredBiInvariantMean_of_folnerBlocks (μ : Measure S)
    (F : I → Set S) (hpos : ∀ i, μ (F i) ≠ 0) (hfin : ∀ i, μ (F i) ≠ ∞)
    {l : Filter I} [NeBot l] (hL : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ)
    (hR : ∀ s : S, QuasiMeasurePreserving (· * s) μ μ)
    (hl : LeftFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l)
    (hr : RightFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l) :
    ∃ m : MeasuredMean μ, m.IsLeftInvariant ∧ m.IsRightInvariant ∧
      m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l := by
  obtain ⟨m, hm, hg⟩ := exists_measuredLeftInvariantMean_of_folnerBlocks μ F hpos hfin hL hl
  exact ⟨m, hm, hg.rightInvariant (fun i ↦ normalizedRestrictedMeasure_absolutelyContinuous μ
    (F i)) hR hr, hg⟩

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.FolnerBanachDensities -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/
/- Adapted for the four-witness certificate: qualify measure evaluation lemmas
   for the pinned mathlib revision. -/




/-!
# Følner and Banach densities on measured semigroups

The limsup and liminf of the normalized block masses are both masses
assigned by left-invariant means generated by the same net. Their bounds
by the upper and lower Banach densities therefore hold for every left
Følner net of compact blocks.
-/

section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Mixing.JdLGBridge

variable {S I : Type*} [Semigroup S] [MeasurableSpace S] {μ : Measure S}

omit [Semigroup S] in
/-- The normalized restriction evaluates measurable sets by the real
measure ratio used in the definitions of the Følner densities. -/
theorem normalizedRestrictedMeasure_real_eq_div (μ : Measure S) (F : Set S)
    {A : Set S} (hA : MeasurableSet A) :
    (normalizedRestrictedMeasure μ F).real A = (μ.real (A ∩ F)) / (μ.real F) := by
  rw [Measure.real, normalizedRestrictedMeasure, Measure.smul_apply,
    Measure.restrict_apply hA, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact mul_comm _ _

/-- Upper left Banach density defined as the supremum of indicator masses
over the left-invariant means on L∞. -/
noncomputable def MeasuredMean.upperBanachDensity (μ : Measure S) (A : Set S)
    (hA : MeasurableSet A) : ℝ :=
  sSup {r : ℝ | ∃ m : MeasuredMean μ, m.IsLeftInvariant ∧ m.mass A hA = r}

/-- A cluster value of the mass of a measurable set along a left Følner net
is its mass for a generated left-invariant mean. -/
theorem exists_generatedLeftMean_mass_eq_clusterPoint
    (F : I → Set S) (hpos : ∀ i, μ (F i) ≠ 0) (hfin : ∀ i, μ (F i) ≠ ∞)
    {l : Filter I} (hns : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ)
    (hν : LeftFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l)
    {A : Set S} (hA : MeasurableSet A) {a : ℝ}
    (ha : MapClusterPt a l (fun i ↦ (normalizedRestrictedMeasure μ (F i)).real A)) :
    ∃ m : MeasuredMean μ, m.IsLeftInvariant ∧ m.mass A hA = a ∧
      m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l := by
  let ν (i : I) := normalizedRestrictedMeasure μ (F i)
  have hp (i : I) : IsProbabilityMeasure (ν i) :=
    normalizedRestrictedMeasure_probability μ (hpos i) (hfin i)
  have hac (i : I) : ν i ≪ μ := normalizedRestrictedMeasure_absolutelyContinuous μ (F i)
  obtain ⟨q, hq, ht⟩ := mapClusterPt_iff_ultrafilter.1 ha
  obtain ⟨m, hm⟩ := exists_measuredMean_of_probability_ultrafilter ν hp hac q
  have hg : m.IsGeneratedBy ν l := ⟨q, hq, hm⟩
  refine ⟨m, hg.leftInvariant hac hns hν, ?_, hg⟩
  refine tendsto_nhds_unique (hm _ (MeasuredMean.memLp_indicator_one hA)) (ht.congr' ?_)
  exact Eventually.of_forall fun i ↦ by
    change (ν i).real A = ∫ s, A.indicator (fun _ ↦ (1 : ℝ)) s ∂ν i
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

section CompactBlocks

variable [TopologicalSpace S] [IsFiniteMeasureOnCompacts μ]

/-- The lower and upper densities of a measurable set along a left Følner
net of compact blocks are realized by generated invariant means. -/
theorem exists_generatedLeftMeans_mass_eq_folner_densities
    (F : I → Set S) (hF : ∀ i, IsCompact (F i)) (hpos : ∀ i, μ (F i) ≠ 0)
    {l : Filter I} [NeBot l] (hns : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ)
    (hν : LeftFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l)
    {A : Set S} (hA : MeasurableSet A) :
    let d (i : I) := (μ.real (A ∩ F i)) / (μ.real (F i))
    (∃ m : MeasuredMean μ, m.IsLeftInvariant ∧ m.mass A hA = liminf d l ∧
      m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l) ∧
    (∃ m : MeasuredMean μ, m.IsLeftInvariant ∧ m.mass A hA = limsup d l ∧
      m.IsGeneratedBy (fun i ↦ normalizedRestrictedMeasure μ (F i)) l) := by
  dsimp only
  simp_rw [← normalizedRestrictedMeasure_real_eq_div μ _ hA]
  let ν (i : I) := normalizedRestrictedMeasure μ (F i)
  let d (i : I) := (ν i).real A
  have hfin (i : I) : μ (F i) ≠ ∞ := (hF i).measure_ne_top
  have hd₁ (i : I) : d i ≤ 1 := by
    let : IsProbabilityMeasure (ν i) := normalizedRestrictedMeasure_probability μ (hpos i) (hfin i)
    exact measureReal_le_one
  have hd₀ (i : I) : 0 ≤ d i := measureReal_nonneg
  have hu : IsBoundedUnder (· ≤ ·) l d :=
    ⟨1, show ∀ᶠ i in l, d i ≤ 1 from Eventually.of_forall hd₁⟩
  have hl : IsBoundedUnder (· ≥ ·) l d :=
    ⟨0, show ∀ᶠ i in l, 0 ≤ d i from Eventually.of_forall hd₀⟩
  exact ⟨exists_generatedLeftMean_mass_eq_clusterPoint F hpos hfin hns hν hA
      (MapClusterPt.liminf hu.isCoboundedUnder_ge hl),
    exists_generatedLeftMean_mass_eq_clusterPoint F hpos hfin hns hν hA
      (MapClusterPt.limsup hl.isCoboundedUnder_le hu)⟩

/-- The lower left Banach density bounds the lower density along each
left Følner net from below, and the upper left Banach density bounds its
upper density from above. -/
theorem folnerBlock_densities_compare_Banach
    (F : I → Set S) (hF : ∀ i, IsCompact (F i)) (hpos : ∀ i, μ (F i) ≠ 0)
    {l : Filter I} [NeBot l] (hns : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ)
    (hν : LeftFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (F i)) l)
    {A : Set S} (hA : MeasurableSet A) :
    let d (i : I) := (μ.real (A ∩ F i)) / (μ.real (F i))
    MeasuredMean.lowerBanachDensity (measure := μ) A hA ≤ liminf d l ∧
      limsup d l ≤ MeasuredMean.upperBanachDensity μ A hA := by
  dsimp only
  obtain ⟨⟨m, hm, hml, _⟩, n, hn, hnu, _⟩ :=
    exists_generatedLeftMeans_mass_eq_folner_densities F hF hpos hns hν hA
  constructor
  · rw [← hml, MeasuredMean.lowerBanachDensity]
    exact csInf_le ⟨0, fun _ ⟨k, _, hk⟩ ↦ hk ▸ k.mass_nonneg hA⟩ ⟨m, hm, rfl⟩
  · rw [← hnu, MeasuredMean.upperBanachDensity]
    exact le_csSup ⟨1, fun _ ⟨k, _, hk⟩ ↦ hk ▸ k.mass_le_one hA⟩ ⟨n, hn, rfl⟩

end CompactBlocks

universe u

variable [TopologicalSpace S]

/-- A compact left Følner net on the underlying measured semigroup.
The index filter is proper and each block has positive measure. -/
structure CompactLeftFolnerNet (μ : Measure S) (I : Type u) where
  indexFilter : Filter I
  proper : NeBot indexFilter
  block : I → Set S
  isCompact : ∀ i, IsCompact (block i)
  measure_ne_zero : ∀ i, μ (block i) ≠ 0
  folner : LeftFolnerProbabilities (fun i ↦ normalizedRestrictedMeasure μ (block i)) indexFilter

/-- Lower left Følner density as the infimum of lower densities over all
left Følner nets in the indicated universe of index types. -/
noncomputable def lowerFolnerDensity (μ : Measure S) (A : Set S) : ℝ :=
  ⨅ N : (Σ I : Type u, CompactLeftFolnerNet μ I),
    liminf (fun i ↦ (μ.real (A ∩ N.2.block i)) / μ.real (N.2.block i)) N.2.indexFilter

/-- Upper left Følner density as the supremum of upper densities over all
left Følner nets in the indicated universe of index types. -/
noncomputable def upperFolnerDensity (μ : Measure S) (A : Set S) : ℝ :=
  ⨆ N : (Σ I : Type u, CompactLeftFolnerNet μ I),
    limsup (fun i ↦ (μ.real (A ∩ N.2.block i)) / μ.real (N.2.block i)) N.2.indexFilter

/-- The comparison between Følner and Banach densities in Section 2.3,
with the Følner densities taken over every compact left Følner net. -/
theorem folner_densities_compare_Banach [IsFiniteMeasureOnCompacts μ]
    [Nonempty (Σ I : Type u, CompactLeftFolnerNet μ I)]
    (hns : ∀ s : S, QuasiMeasurePreserving (s * ·) μ μ)
    {A : Set S} (hA : MeasurableSet A) :
    MeasuredMean.lowerBanachDensity (measure := μ) A hA ≤ lowerFolnerDensity.{u} μ A ∧
      upperFolnerDensity.{u} μ A ≤ MeasuredMean.upperBanachDensity μ A hA := by
  have h (N : Σ I : Type u, CompactLeftFolnerNet μ I) :=
    @folnerBlock_densities_compare_Banach _ N.1 _ _ μ _ _ N.2.block N.2.isCompact
      N.2.measure_ne_zero N.2.indexFilter N.2.proper hns N.2.folner A hA
  exact ⟨le_ciInf fun N ↦ (h N).1, ciSup_le fun N ↦ (h N).2⟩

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.DiscreteFolnerVariation -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/
/- Adapted for the four-witness certificate: qualify measure evaluation lemmas
   for the pinned mathlib revision. -/






/-!
# Total-variation defect of a finite counting block

A translation need only be a function, possibly identifying points of the
block. Choose one preimage for each point common to the original block and
its translated image. These paired terms cancel in the difference of the
averages. The remaining terms attain the total-variation bound when tested
by the sign of the complement of the translated image in the original block.
-/

section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology symmDiff

namespace Mixing.JdLGBridge

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Integration over a normalized finite counting block equals its ordinary
finite average. -/
theorem integral_normalizedCountingBlock (F : Finset S) (g : S → ℝ) :
    (∫ s, g s ∂normalizedRestrictedMeasure Measure.count (F : Set S)) =
      (∑ s ∈ F, g s) / (F.card : ℝ) := by
  have hi : IntegrableOn g (F : Set S) Measure.count := by
    rw [← (F : Set S).biUnion_of_singleton]
    apply integrableOn_finset_iUnion.2
    intro s _
    exact integrableOn_singleton (by finiteness) (by rw [Measure.count_singleton]; norm_num)
  rw [normalizedRestrictedMeasure_integral_eq_div, setIntegral_finset _ hi,
    Measure.real, Measure.count_apply_finset, ENNReal.toReal_natCast]
  simp only [count_real_singleton, one_smul]

variable [DecidableEq S]

omit [DecidableEq S] in
/-- A nonempty finite counting block gives a probability measure. -/
theorem normalizedCountingBlock_probability (F : Finset S) (hF : F.Nonempty) :
    IsProbabilityMeasure (normalizedRestrictedMeasure Measure.count (F : Set S)) :=
  normalizedRestrictedMeasure_probability Measure.count
    (by rw [Measure.count_apply_finset]; exact_mod_cast hF.card_ne_zero)
    (by rw [Measure.count_apply_finset]; exact ENNReal.natCast_ne_top _)

/-- The total-variation norm, expressed as the maximum normalized integral
defect over all real measurable tests of norm at most one, is twice the
proportion of the original finite block missing from its translated image. -/
theorem isGreatest_countingBlock_translation_defect
    (F : Finset S) (hF : F.Nonempty) (t : S → S) :
    let ν := normalizedRestrictedMeasure Measure.count (F : Set S)
    IsGreatest {r : ℝ | ∃ g : S → ℝ, Measurable g ∧ (∀ s, ‖g s‖ ≤ 1) ∧
      ‖(∫ s, g (t s) ∂ν) - ∫ s, g s ∂ν‖ = r}
      (2 * ((F \ F.image t).card : ℝ) / (F.card : ℝ)) := by
  classical
  let : Nonempty S := ⟨hF.choose⟩
  let G := F ∩ F.image t
  let u := invFunOn t (F : Set S)
  let P := G.image u
  let D := F \ F.image t
  have hinv (y : S) (hy : y ∈ G) : u y ∈ F ∧ t (u y) = y := by
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hy).2
    exact invFunOn_pos ⟨x, hx, hxy⟩
  have hinj : Set.InjOn u (G : Set S) := by
    intro x hx y hy he
    rw [← (hinv x hx).2, ← (hinv y hy).2, he]
  have hPF : P ⊆ F := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (hinv y hy).1
  have hG : F \ G = D := Finset.sdiff_inter_self_left _ _
  have hc : (F \ P).card = D.card := by
    rw [← hG, Finset.card_sdiff_of_subset hPF,
      Finset.card_sdiff_of_subset Finset.inter_subset_left,
      Finset.card_image_of_injOn hinj]
  have hsum (g : S → ℝ) : (∑ x ∈ F, g (t x)) - (∑ x ∈ F, g x) =
      (∑ x ∈ F \ P, g (t x)) - (∑ x ∈ D, g x) := by
    have hs : (∑ x ∈ P, g (t x)) = ∑ y ∈ G, g y := by
      change (∑ x ∈ G.image u, g (t x)) = _
      rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
      exact Finset.sum_congr rfl (fun y hy ↦ congrArg g (hinv y hy).2)
    rw [← hG]
    linarith [Finset.sum_sdiff (f := fun x ↦ g (t x)) hPF,
      Finset.sum_sdiff (f := g) (Finset.inter_subset_left : G ⊆ F)]
  have hn (g : S → ℝ) :
      ‖(∫ s, g (t s) ∂normalizedRestrictedMeasure Measure.count (F : Set S)) -
        ∫ s, g s ∂normalizedRestrictedMeasure Measure.count (F : Set S)‖ =
      ‖(∑ x ∈ F \ P, g (t x)) - ∑ x ∈ D, g x‖ / (F.card : ℝ) := by
    rw [integral_normalizedCountingBlock, integral_normalizedCountingBlock,
      ← sub_div, hsum g, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hb (K : Finset S) (g : S → ℝ) (hg : ∀ x, ‖g x‖ ≤ 1) :
      ‖∑ s ∈ K, g s‖ ≤ (K.card : ℝ) := calc
    _ ≤ ∑ s ∈ K, ‖g s‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ K, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ hg s
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  constructor
  · let g (s : S) : ℝ := if s ∈ D then -1 else 1
    refine ⟨g, Measurable.of_discrete, fun s ↦ ?_, ?_⟩
    · by_cases hs : s ∈ D <;> simp [g, hs]
    · rw [hn]
      have hpos : (∑ x ∈ F \ P, g (t x)) = ((F \ P).card : ℝ) := by
        calc
          _ = ∑ _x ∈ F \ P, (1 : ℝ) := Finset.sum_congr rfl fun x hx ↦ by
            have ht : t x ∈ F.image t := Finset.mem_image_of_mem t (Finset.mem_sdiff.1 hx).1
            have hd : t x ∉ D := fun h ↦ (Finset.mem_sdiff.1 h).2 ht
            simp [g, hd]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hneg : (∑ x ∈ D, g x) = -(D.card : ℝ) := by
        calc
          _ = ∑ _x ∈ D, (-1 : ℝ) := Finset.sum_congr rfl fun x hx ↦ by simp [g, hx]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hpos, hneg, hc, sub_neg_eq_add,
        Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      congr 1
      ring
  · rintro r ⟨g, _, hg, rfl⟩
    rw [hn]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    have h₁ := hb (F \ P) (g ∘ t) (fun x ↦ hg (t x))
    have h₂ := hb D g hg
    change ‖∑ x ∈ F \ P, g (t x)‖ ≤ ((F \ P).card : ℝ) at h₁
    rw [hc] at h₁
    change _ ≤ 2 * (D.card : ℝ)
    linarith

omit [DiscreteMeasurableSpace S] [DecidableEq S] in
private theorem integral_sign_indicator (ν : Measure S) [IsProbabilityMeasure ν]
    {A : Set S} (hA : MeasurableSet A) :
    (∫ s, 2 * A.indicator (fun _ ↦ (1 : ℝ)) s - 1 ∂ν) = 2 * ν.real A - 1 := by
  have hI := (integrable_const (1 : ℝ) : Integrable (fun _ : S ↦ (1 : ℝ)) ν).indicator hA
  rw [integral_sub (hI.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator hA, setIntegral_const, integral_const, smul_eq_mul, smul_eq_mul,
    probReal_univ, one_mul, mul_one]

/-- The Hahn–Jordan total variation of the difference between the
translated counting probability and the original counting probability. -/
theorem countingBlock_totalVariation_map_sub
    (F : Finset S) (hF : F.Nonempty) (t : S → S) :
    let ν := normalizedRestrictedMeasure Measure.count (F : Set S)
    letI : IsProbabilityMeasure ν := normalizedCountingBlock_probability F hF
    ((ν.map t).toSignedMeasure - ν.toSignedMeasure).totalVariation.real univ =
      2 * ((F \ F.image t).card : ℝ) / (F.card : ℝ) := by
  classical
  let ν := normalizedRestrictedMeasure Measure.count (F : Set S)
  have hcount : IsProbabilityMeasure ν := normalizedCountingBlock_probability F hF
  let : IsProbabilityMeasure ν := hcount
  let θ := ν.map t
  have htm : Measurable t := Measurable.of_discrete
  let : IsProbabilityMeasure θ := (Measure.isProbabilityMeasure_map_iff htm.aemeasurable).2 hcount
  let σ := θ.toSignedMeasure - ν.toSignedMeasure
  let D := F \ F.image t
  have hσ (A : Set S) : σ A = θ.real A - ν.real A :=
    Measure.toSignedMeasure_sub_apply MeasurableSet.of_discrete
  have hsum (A : Set S) : σ A + σ Aᶜ = 0 := by
    rw [← σ.of_union disjoint_compl_right MeasurableSet.of_discrete MeasurableSet.of_discrete,
      union_compl_self, hσ, probReal_univ, probReal_univ, sub_self]
  change σ.totalVariation.real univ = 2 * (D.card : ℝ) / (F.card : ℝ)
  apply le_antisymm
  · obtain ⟨A, hA, hAp, hAn, hpos, hneg⟩ := σ.toJordanDecomposition_spec
    have hvar : σ.totalVariation.real univ = 2 * σ A := by
      rw [SignedMeasure.totalVariation, measureReal_add_apply, hpos, hneg,
        σ.toMeasureOfZeroLE_real_apply hAp hA MeasurableSet.univ,
        σ.toMeasureOfLEZero_real_apply hAn hA.compl MeasurableSet.univ, inter_univ, inter_univ]
      linarith [hsum A]
    let g (s : S) : ℝ := 2 * A.indicator (fun _ ↦ (1 : ℝ)) s - 1
    have hg (s : S) : ‖g s‖ ≤ 1 := by
      by_cases hs : s ∈ A <;> norm_num [g, hs]
    have he : ‖(∫ s, g (t s) ∂ν) - ∫ s, g s ∂ν‖ = σ.totalVariation.real univ := by
      have hgm : Measurable g := Measurable.of_discrete
      rw [← integral_map htm.aemeasurable hgm.aestronglyMeasurable]
      change ‖(∫ s, g s ∂θ) - ∫ s, g s ∂ν‖ = _
      dsimp only [g]
      rw [integral_sign_indicator θ hA, integral_sign_indicator ν hA, hvar, hσ]
      have hpos' := σ.nonneg_of_zero_le_restrict hAp
      rw [hσ] at hpos'
      rw [Real.norm_of_nonneg (by linarith)]
      ring
    exact (isGreatest_countingBlock_translation_defect F hF t).2
      ⟨g, Measurable.of_discrete, hg, he⟩
  · let B : Set S := D
    have hB : MeasurableSet B := MeasurableSet.of_discrete
    have hBD (s : S) (hs : s ∈ F) : t s ∉ B :=
      fun hd ↦ (Finset.mem_sdiff.1 hd).2 (Finset.mem_image_of_mem t hs)
    have hθB : θ.real B = 0 := by
      rw [Measure.real, Measure.map_apply htm hB]
      have hpre : (t ⁻¹' B) ∩ (F : Set S) = ∅ :=
        eq_empty_iff_forall_notMem.2 fun s hs ↦ hBD s hs.2 hs.1
      change (normalizedRestrictedMeasure Measure.count (F : Set S) (t ⁻¹' B)).toReal = 0
      rw [normalizedRestrictedMeasure, Measure.smul_apply, Measure.restrict_apply (htm hB), hpre,
        measure_empty, smul_zero, ENNReal.toReal_zero]
    have hνB : ν.real B = (D.card : ℝ) / (F.card : ℝ) := by
      rw [normalizedRestrictedMeasure_real_eq_div Measure.count (F : Set S) hB,
        inter_eq_left.2 (show B ⊆ (F : Set S) from Finset.sdiff_subset)]
      simp only [B, Measure.real, Measure.count_apply_finset, ENNReal.toReal_natCast]
    have hsB : σ B = -ν.real B := by rw [hσ, hθB, zero_sub]
    have hsBc : σ Bᶜ = ν.real B := by linarith [hsum B]
    have hm := add_le_add (σ.norm_le_totalVariation B) (σ.norm_le_totalVariation Bᶜ)
    rw [hsB, hsBc, norm_neg, Real.norm_of_nonneg measureReal_nonneg,
      measureReal_add_measureReal_compl hB, hνB] at hm
    rwa [mul_div_assoc, two_mul]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- For an injective translation the symmetric-difference cardinality is
twice the number of points missing from the translated image. -/
theorem card_symmDiff_image_eq_two_mul_sdiff
    (F : Finset S) {t : S → S} (ht : Injective t) :
    (F ∆ F.image t).card = 2 * (F \ F.image t).card := by
  have hd : _root_.Disjoint (F \ F.image t) (F.image t \ F) :=
    Finset.disjoint_left.2 fun _ hx hy ↦ (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 hy).1
  have hc : (F \ F.image t).card = (F.image t \ F).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.2 (Finset.card_image_of_injective F ht).symm
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd, ← hc, two_mul]

variable {I : Type*} [Semigroup S]

/-- For counting measure, the left Følner probability condition is equivalent
to the strong Følner condition given by the proportion missing from the
left-translated block. No cancellation assumption is needed. -/
theorem leftFolnerProbabilities_counting_iff_strongFolner
    (F : I → Finset S) (hF : ∀ i, (F i).Nonempty) (l : Filter I) :
    LeftFolnerProbabilities
      (fun i ↦ normalizedRestrictedMeasure Measure.count (F i : Set S)) l ↔
    ∀ s : S, Tendsto (fun i ↦ ((F i \ (F i).image (s * ·)).card : ℝ) / (F i).card)
      l (𝓝 0) := by
  let ν (i : I) := normalizedRestrictedMeasure Measure.count (F i : Set S)
  let d (s : S) (i : I) := ((F i \ (F i).image (s * ·)).card : ℝ) / (F i).card
  have hnonneg (s : S) (i : I) : 0 ≤ d s i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmax (s : S) (i : I) := isGreatest_countingBlock_translation_defect (F i) (hF i) (s * ·)
  constructor
  · intro h s
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [h s (2 * ε) (by positivity)] with i hi
    obtain ⟨g, hg, hgn, he⟩ := (hmax s i).1
    have hb := hi g hg hgn
    change ‖(∫ x, g (s * x) ∂ν i) - ∫ x, g x ∂ν i‖ = _ at he
    rw [he, mul_div_assoc] at hb
    change 2 * d s i < 2 * ε at hb
    change dist (d s i) 0 < ε
    rw [dist_zero_right, Real.norm_of_nonneg (hnonneg s i)]
    linarith
  · intro h s ε hε
    filter_upwards [Metric.tendsto_nhds.1 (h s) (ε / 2) (by positivity)] with i hi g hg hgn
    change dist (d s i) 0 < ε / 2 at hi
    rw [dist_zero_right, Real.norm_of_nonneg (hnonneg s i)] at hi
    have hb := (hmax s i).2 ⟨g, hg, hgn, rfl⟩
    rw [mul_div_assoc] at hb
    exact hb.trans_lt (show 2 * d s i < ε by linarith)

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.Largeness -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/





/-!
# Thickly syndetic principal right ideals

Lemma 2.5 of arXiv:2509.24003v3 is proved here using finite intersections of
principal right ideals. The definitions are the finite-set formulations from
Section 2.5.1 of the paper.
-/

section

namespace Mixing.JdLGBridge

variable {S : Type*} [Semigroup S]

/-- Principal right ideals have nonempty pairwise intersection. -/
def IsLeftReversible (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, ∃ x y : S, a * x = b * y

/-- Every finite set has a right translate contained in `A`. -/
def IsThick (A : Set S) : Prop :=
  ∀ F : Finset S, ∃ x : S, ∀ a ∈ F, a * x ∈ A

/-- A nonempty finite union of left preimages of `A` is thick. -/
def IsPiecewiseSyndetic (A : Set S) : Prop :=
  ∃ H : Finset S, H.Nonempty ∧ IsThick {x | ∃ h ∈ H, h * x ∈ A}

/-- A set is thickly syndetic when it meets every piecewise syndetic set. -/
def IsThicklySyndetic (A : Set S) : Prop :=
  ∀ B : Set S, IsPiecewiseSyndetic B → (A ∩ B).Nonempty

theorem IsPiecewiseSyndetic.mono {A B : Set S} (hA : IsPiecewiseSyndetic A) (hAB : A ⊆ B) :
    IsPiecewiseSyndetic B := by
  obtain ⟨H, hH, hthick⟩ := hA
  refine ⟨H, hH, fun F ↦ ?_⟩
  obtain ⟨x, hx⟩ := hthick F
  refine ⟨x, fun a ha ↦ ?_⟩
  obtain ⟨h, hh, hm⟩ := hx a ha
  exact ⟨h, hh, hAB hm⟩

private theorem exists_common_right_multiple [Nonempty S] (hreversible : IsLeftReversible S)
    (F : Finset S) : ∃ x : S, ∀ a ∈ F, ∃ y : S, x = a * y := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary S, by simp⟩
  | @insert a F _ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨u, v, huv⟩ := hreversible x a
    refine ⟨x * u, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨v, huv⟩
    · obtain ⟨w, hw⟩ := hx b hb
      exact ⟨w * u, by rw [hw, mul_assoc]⟩

/-- Lemma 2.5, first conclusion. The complement of a principal right ideal of
a left reversible semigroup is never piecewise syndetic. -/
theorem not_piecewiseSyndetic_compl_principal_right_ideal
    (hreversible : IsLeftReversible S) (a : S) :
    ¬ IsPiecewiseSyndetic (Set.range (fun x : S ↦ a * x))ᶜ := by
  classical
  let : Nonempty S := ⟨a⟩
  intro hpiecewise
  obtain ⟨H, _, hthick⟩ := hpiecewise
  have hright (h : S) : ∃ t : S, h * t ∈ Set.range (fun x : S ↦ a * x) := by
    obtain ⟨u, v, huv⟩ := hreversible h a
    exact ⟨u, v, huv.symm⟩
  let t := fun h ↦ (hright h).choose
  have ht (h : S) := (hright h).choose_spec
  obtain ⟨r, hr⟩ := exists_common_right_multiple hreversible (H.image t)
  obtain ⟨x, hx⟩ := hthick {r}
  obtain ⟨h, hh, hbad⟩ := hx r (Finset.mem_singleton_self r)
  obtain ⟨u, hu⟩ := hr (t h) (Finset.mem_image_of_mem t hh)
  obtain ⟨v, hv⟩ := ht h
  change a * v = h * t h at hv
  apply hbad
  refine ⟨v * (u * x), ?_⟩
  calc
    a * (v * (u * x)) = (a * v) * (u * x) := (mul_assoc _ _ _).symm
    _ = (h * t h) * (u * x) := by rw [hv]
    _ = h * ((t h * u) * x) := by simp only [mul_assoc]
    _ = h * (r * x) := by rw [← hu]

/-- Lemma 2.5, second conclusion. A principal right ideal is thickly syndetic
in a left reversible semigroup. -/
theorem thicklySyndetic_principal_right_ideal (hreversible : IsLeftReversible S) (a : S) :
    IsThicklySyndetic (Set.range (fun x : S ↦ a * x)) := by
  intro B hB
  by_contra hnone
  have hsub : B ⊆ (Set.range (fun x : S ↦ a * x))ᶜ :=
    fun b hb ha ↦ hnone ⟨b, ha, hb⟩
  exact not_piecewiseSyndetic_compl_principal_right_ideal hreversible a (hB.mono hsub)

end Mixing.JdLGBridge
end

/-! ## Mixing.SupportingJdLG.Ultrafilters -/

/-
Adapted from the Apache-2.0 Lean certificate for arXiv:2509.24003v3
by Sohail Farhangi, in the Lean-Certificates repository.
This copy changes local imports and isolates its namespaces.
-/






/-!
# Ultrafilter limits of semigroup homomorphisms

The compact semigroup extension used in Section 5 of Barthmann, Farhangi and
Kuznetsova, arXiv:2509.24003v3.
-/

section

open Filter Set
open scoped Topology

namespace Mixing.JdLGBridge

/-- The Stone–Čech product of ultrafilters on a discrete semigroup. -/
scoped instance ultrafilterSemigroup {S : Type*} [Semigroup S] : Semigroup (Ultrafilter S) :=
  Ultrafilter.semigroup

/-- Evaluation of the Stone–Čech extension gives the ultrafilter limit. -/
theorem tendsto_ultrafilterExtend {S T : Type*} [TopologicalSpace T] [T2Space T]
    [CompactSpace T] (f : S → T) (p : Ultrafilter S) :
    Tendsto f (p : Filter S) (𝓝 (Ultrafilter.extend f p)) :=
  ultrafilter_extend_eq_iff.mp rfl

/-- The extension to ultrafilters of a homomorphism into a compact Hausdorff semitopological
semigroup is multiplicative. -/
theorem ultrafilterExtend_mul {S T : Type*} [Semigroup S] [Semigroup T] [TopologicalSpace T]
    [T2Space T] [CompactSpace T] (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) (p q : Ultrafilter S) :
    Ultrafilter.extend f (p * q) = Ultrafilter.extend f p * Ultrafilter.extend f q := by
  apply ultrafilter_extend_eq_iff.mpr
  change Tendsto f ((p * q : Ultrafilter S) : Filter S) _
  rw [Filter.tendsto_def]
  intro neighborhood hNeighborhood
  obtain ⟨U, hSubset, hOpen, hProduct⟩ := mem_nhds_iff.mp hNeighborhood
  change ∀ᶠ s in ((p * q : Ultrafilter S) : Filter S), f s ∈ neighborhood
  rw [Ultrafilter.eventually_mul]
  have hOuter : ∀ᶠ x in (p : Filter S), f x * Ultrafilter.extend f q ∈ U :=
    (((continuousRight _).tendsto _).comp (tendsto_ultrafilterExtend f p)).eventually
      (hOpen.mem_nhds hProduct)
  filter_upwards [hOuter] with x hx
  have hInner : ∀ᶠ y in (q : Filter S), f x * f y ∈ U :=
    (((continuousLeft _).tendsto _).comp (tendsto_ultrafilterExtend f q)).eventually
      (hOpen.mem_nhds hx)
  filter_upwards [hInner] with y hy
  rw [map_mul]
  exact hSubset hy

/-- The Stone–Čech extension is onto a compact Hausdorff target if the original map has
dense range. -/
theorem surjective_ultrafilterExtend {S T : Type*} [TopologicalSpace T] [T2Space T]
    [CompactSpace T] (f : S → T) (hDense : DenseRange f) :
    Function.Surjective (Ultrafilter.extend f) := by
  have hClosed : IsClosed (range (Ultrafilter.extend f)) :=
    (isCompact_range (continuous_ultrafilter_extend f)).isClosed
  have hSubset : range f ⊆ range (Ultrafilter.extend f) := by
    rintro _ ⟨s, rfl⟩
    exact ⟨pure s, ultrafilter_extend_pure f s⟩
  exact fun x ↦ closure_minimal hSubset hClosed (hDense x)

/-- The compact semigroup limit map as a multiplicative homomorphism. -/
noncomputable def ultrafilterExtension {S T : Type*} [Semigroup S] [Semigroup T]
    [TopologicalSpace T] [T2Space T] [CompactSpace T]
    (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) : Ultrafilter S →ₙ* T where
  toFun := Ultrafilter.extend f
  map_mul' := ultrafilterExtend_mul continuousLeft continuousRight f

section SmallestIdeal

variable {M : Type*} [Semigroup M]

/-- Stability of a set under arbitrary multiplication from either side. -/
def IsTwoSidedIdeal (I : Set M) : Prop :=
  LeftIdeal I ∧ ∀ ⦃a⦄, a ∈ I → ∀ b, a * b ∈ I

/-- The intersection of all nonempty two-sided ideals. In the compact Hausdorff setting of
Section 5 this is a nonempty two-sided ideal, as proved below. -/
def smallestIdeal (M : Type*) [Semigroup M] : Set M :=
  {a | ∀ I : Set M, I.Nonempty → IsTwoSidedIdeal I → a ∈ I}

/-- A point of the smallest ideal belongs to every nonempty two-sided ideal. -/
theorem smallestIdeal_subset {I : Set M} (hNonempty : I.Nonempty) (hIdeal : IsTwoSidedIdeal I) :
    smallestIdeal M ⊆ I := fun _ hx ↦ hx I hNonempty hIdeal

/-- The intersection defining the smallest ideal is stable under both multiplications. -/
theorem smallestIdeal_isTwoSidedIdeal : IsTwoSidedIdeal (smallestIdeal M) := by
  constructor
  · intro a b hb I hNonempty hIdeal
    exact hIdeal.1 a (hb I hNonempty hIdeal)
  · intro a ha b I hNonempty hIdeal
    exact hIdeal.2 (ha I hNonempty hIdeal) b

/-- Every minimal left ideal lies in the smallest two-sided ideal. -/
theorem minimalLeftIdeal_subset_smallestIdeal {L : Set M} (hL : MinimalLeftIdeal L) :
    L ⊆ smallestIdeal M := by
  intro x hx I hNonempty hIdeal
  obtain ⟨a, ha⟩ := hNonempty
  have hRange : range (· * (a * x)) = L :=
    principal_eq_of_minimalLeftIdeal hL (hL.2.1 a hx)
  have hxRange : x ∈ range (· * (a * x)) := hRange.symm ▸ hx
  obtain ⟨b, hb⟩ := hxRange
  exact hb ▸ hIdeal.1 b (hIdeal.2 ha x)

/-- The smallest two-sided ideal of a compact Hausdorff right topological semigroup
contains an idempotent. -/
theorem exists_idempotent_in_smallestIdeal [Nonempty M] [TopologicalSpace M] [T2Space M]
    [CompactSpace M] (continuousRight : ∀ b : M, Continuous (· * b)) :
    ∃ p ∈ smallestIdeal M, p * p = p := by
  obtain ⟨L, hCompact, hL⟩ := exists_compact_minimalLeftIdeal continuousRight
  obtain ⟨p, hp, hIdempotent⟩ := exists_idempotent_in_compact_subsemigroup continuousRight
    L hL.1 hCompact fun a _ _ hb ↦ hL.2.1 a hb
  exact ⟨p, minimalLeftIdeal_subset_smallestIdeal hL hp, hIdempotent⟩

/-- Each point of the smallest two-sided ideal belongs to a compact minimal left ideal. -/
theorem exists_compact_minimalLeftIdeal_of_mem_smallestIdeal [Nonempty M] [TopologicalSpace M]
    [T2Space M] [CompactSpace M] (continuousRight : ∀ b : M, Continuous (· * b))
    {p : M} (hp : p ∈ smallestIdeal M) :
    ∃ L : Set M, IsCompact L ∧ MinimalLeftIdeal L ∧ p ∈ L := by
  obtain ⟨L, hCompact, hL⟩ := exists_compact_minimalLeftIdeal continuousRight
  let I : Set M := ⋃ t : M, (· * t) '' L
  obtain ⟨a, ha⟩ := hL.1
  have hNonempty : I.Nonempty := ⟨a * a, mem_iUnion.mpr ⟨a, ⟨a, ha, rfl⟩⟩⟩
  have hIdeal : IsTwoSidedIdeal I := by
    constructor
    · intro x y hy
      obtain ⟨t, a, ha, rfl⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨t, x * a, hL.2.1 x ha, mul_assoc x a t⟩
    · intro y hy x
      obtain ⟨t, a, ha, rfl⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨t * x, a, ha, (mul_assoc a t x).symm⟩
  obtain ⟨t, ht⟩ := mem_iUnion.mp (smallestIdeal_subset hNonempty hIdeal hp)
  exact ⟨(· * t) '' L, hCompact.image (continuousRight t), minimalLeftIdeal_image hL t, ht⟩

end SmallestIdeal

/-- There is a minimal idempotent ultrafilter on every nonempty discrete semigroup. -/
theorem exists_idempotent_ultrafilter_in_smallestIdeal {S : Type*} [Semigroup S] [Nonempty S] :
    ∃ p ∈ smallestIdeal (Ultrafilter S), p * p = p := by
  let : Nonempty (Ultrafilter S) := ⟨pure (Classical.choice ‹Nonempty S›)⟩
  exact exists_idempotent_in_smallestIdeal Ultrafilter.continuous_mul_left

section GroupIdeal

variable {S T : Type*} [Semigroup S] [Semigroup T] [TopologicalSpace T]
  [CompactSpace T] [T2Space T]

/-- A group ideal of a compact Hausdorff semigroup with continuous right translations
is closed, as it is the image of the entire semigroup under multiplication by the identity. -/
theorem GroupIdeal.isClosed_carrier (K : GroupIdeal T)
    (continuousRight : ∀ b : T, Continuous (· * b)) : IsClosed K.carrier := by
  have hRange : range (· * K.identity) = K.carrier := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ K.mul_mem_left y K.identity_mem,
      fun hx ↦ ⟨x, K.mul_identity hx⟩⟩
  rw [← hRange]
  exact (isCompact_range (continuousRight K.identity)).isClosed

/-- The image of the closure of the smallest ideal of the Stone–Čech semigroup
is the group ideal of the target. -/
theorem GroupIdeal.ultrafilterExtend_mem_of_mem_closure_smallestIdeal
    (K : GroupIdeal T) (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) (hDense : DenseRange f)
    {p : Ultrafilter S} (hp : p ∈ closure (smallestIdeal (Ultrafilter S))) :
    Ultrafilter.extend f p ∈ K.carrier := by
  let φ := ultrafilterExtension continuousLeft continuousRight f
  have hNonempty : (φ ⁻¹' K.carrier).Nonempty := by
    obtain ⟨q, hq⟩ := surjective_ultrafilterExtend f hDense K.identity
    refine ⟨q, ?_⟩
    change Ultrafilter.extend f q ∈ K.carrier
    rw [hq]
    exact K.identity_mem
  have hIdeal : IsTwoSidedIdeal (φ ⁻¹' K.carrier) := by
    constructor
    · intro a b hb
      change φ (a * b) ∈ K.carrier
      rw [map_mul]
      exact K.mul_mem_left _ hb
    · intro a ha b
      change φ (a * b) ∈ K.carrier
      rw [map_mul]
      exact K.mul_mem_right ha _
  exact closure_minimal (smallestIdeal_subset hNonempty hIdeal)
    ((K.isClosed_carrier continuousRight).preimage (continuous_ultrafilter_extend f)) hp

/-- Theorem 5.2(i) in the compact operator-semigroup formulation: an idempotent in
the closure of the smallest ideal converges to the identity of the group ideal. -/
theorem GroupIdeal.ultrafilterExtend_eq_identity_of_idempotent
    (K : GroupIdeal T) (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) (hDense : DenseRange f)
    {p : Ultrafilter S} (hp : p ∈ closure (smallestIdeal (Ultrafilter S))) (hpp : p * p = p) :
    Ultrafilter.extend f p = K.identity := by
  apply K.eq_identity_of_idempotent
    (K.ultrafilterExtend_mem_of_mem_closure_smallestIdeal continuousLeft continuousRight f
      hDense hp)
  rw [← ultrafilterExtend_mul continuousLeft continuousRight f, hpp]

/-- The ultrafilter convergence statement in Theorem 5.2(i). -/
theorem GroupIdeal.tendsto_identity_of_idempotent
    (K : GroupIdeal T) (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) (hDense : DenseRange f)
    {p : Ultrafilter S} (hp : p ∈ closure (smallestIdeal (Ultrafilter S))) (hpp : p * p = p) :
    Tendsto f (p : Filter S) (𝓝 K.identity) := by
  rw [← K.ultrafilterExtend_eq_identity_of_idempotent continuousLeft continuousRight f
    hDense hp hpp]
  exact tendsto_ultrafilterExtend f p

/-- The image of every idempotent ultrafilter under the compact group retraction is its
identity. This is the semigroup step in Lemma 5.1(i). -/
theorem GroupIdeal.groupRetraction_ultrafilterExtend_eq_one_of_idempotent
    (K : GroupIdeal T) (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T)
    {p : Ultrafilter S} (hp : p * p = p) :
    K.groupRetraction (Ultrafilter.extend f p) = 1 := by
  have h := congrArg K.groupRetraction
    ((ultrafilterExtend_mul continuousLeft continuousRight f p p).symm.trans
      (congrArg (Ultrafilter.extend f) hp))
  rw [map_mul] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

end GroupIdeal

section IP

variable {S : Type*} [Semigroup S]

/-- An IP set contains all nonempty ordered finite products of an infinite sequence. -/
def IsIP (A : Set S) : Prop := ∃ a : Stream' S, ∀ s, Hindman.FP a s → s ∈ A

/-- An IP-star set meets every IP set. -/
def IsIPStar (A : Set S) : Prop := ∀ B : Set S, IsIP B → (A ∩ B).Nonempty

/-- The idempotent-ultrafilter characterization of IP sets from Section 2.5.1. -/
theorem isIP_iff_exists_idempotent_mem {A : Set S} :
    IsIP A ↔ ∃ p : Ultrafilter S, p * p = p ∧ A ∈ p := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨p, hp, hProducts⟩ := Hindman.exists_idempotent_ultrafilter_le_FP a
    exact ⟨p, hp, hProducts.mono fun s hs ↦ ha s hs⟩
  · rintro ⟨p, hp, hA⟩
    exact Hindman.exists_FP_of_large p hp A hA

/-- The idempotent-ultrafilter characterization of IP-star sets from Section 2.5.1. -/
theorem isIPStar_iff_forall_idempotent_mem {A : Set S} :
    IsIPStar A ↔ ∀ p : Ultrafilter S, p * p = p → A ∈ p := by
  constructor
  · intro h p hp
    by_contra hA
    have hAc : Aᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hA
    obtain ⟨x, hx, hxc⟩ := h Aᶜ (isIP_iff_exists_idempotent_mem.mpr ⟨p, hp, hAc⟩)
    exact hxc hx
  · intro h B hB
    obtain ⟨p, hp, hBp⟩ := isIP_iff_exists_idempotent_mem.mp hB
    exact Ultrafilter.nonempty_of_mem (inter_mem (h p hp) hBp)

end IP

section Syndetic

variable {S : Type*} [Semigroup S]

private theorem mem_pure_mul_iff (s : S) (q : Ultrafilter S) (A : Set S) :
    A ∈ ((pure s : Ultrafilter S) * q) ↔ {t | s * t ∈ A} ∈ q := by
  change (∀ᶠ t in (((pure s : Ultrafilter S) * q) : Filter S), t ∈ A) ↔ _
  rw [Ultrafilter.eventually_mul]
  exact Ultrafilter.mem_pure

private theorem thick_iff_exists_ultrafilter {A : Set S} :
    IsThick A ↔ ∃ q : Ultrafilter S, ∀ a : S, {t | a * t ∈ A} ∈ q := by
  constructor
  · intro hThick
    classical
    let translate (a : S) : Set S := {t | a * t ∈ A}
    have hFinite (F : Finset (Set S)) (hF : (F : Set (Set S)) ⊆ range translate) :
        (⋂₀ (F : Set (Set S))).Nonempty := by
      have hPreimage (B : F) : ∃ a, translate a = B := hF B.2
      let select (B : F) : S := (hPreimage B).choose
      obtain ⟨x, hx⟩ := hThick (F.attach.image select)
      refine ⟨x, mem_sInter.mpr fun B hB ↦ ?_⟩
      have hSelect : select ⟨B, hB⟩ ∈ F.attach.image select :=
        Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
      have hMem : x ∈ translate (select ⟨B, hB⟩) := hx _ hSelect
      have hEq : translate (select ⟨B, hB⟩) = B := (hPreimage ⟨B, hB⟩).choose_spec
      rwa [hEq] at hMem
    obtain ⟨q, hq⟩ :=
      Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (range translate) hFinite
    exact ⟨q, fun a ↦ hq (mem_range_self a)⟩
  · rintro ⟨q, hq⟩ F
    have h : ∀ᶠ x in (q : Filter S), ∀ a ∈ F, a * x ∈ A :=
      (eventually_all_finset F).mpr fun a _ ↦ hq a
    exact h.exists

/-- The finite-translate definition of piecewise syndeticity agrees with membership in
an ultrafilter in the smallest two-sided ideal. -/
theorem isPiecewiseSyndetic_iff_exists_mem_smallestIdeal [Nonempty S] {A : Set S} :
    IsPiecewiseSyndetic A ↔ ∃ p ∈ smallestIdeal (Ultrafilter S), A ∈ p := by
  constructor
  · rintro ⟨H, _, hThick⟩
    let B : Set S := {x | ∃ s ∈ H, s * x ∈ A}
    obtain ⟨q, hq⟩ := thick_iff_exists_ultrafilter.mp hThick
    obtain ⟨p, hp, _⟩ := exists_idempotent_ultrafilter_in_smallestIdeal (S := S)
    have hpq : p * q ∈ smallestIdeal (Ultrafilter S) := smallestIdeal_isTwoSidedIdeal.2 hp q
    have hB : ∀ᶠ t in ((p * q : Ultrafilter S) : Filter S), ∃ s ∈ H, s * t ∈ A := by
      change ∀ᶠ t in ((p * q : Ultrafilter S) : Filter S), t ∈ B
      rw [Ultrafilter.eventually_mul]
      exact Eventually.of_forall fun s ↦ hq s
    obtain ⟨s, _, hs⟩ := (Ultrafilter.eventually_exists_mem_iff H.finite_toSet).mp hB
    exact ⟨(pure s : Ultrafilter S) * (p * q), smallestIdeal_isTwoSidedIdeal.1 _ hpq,
      (mem_pure_mul_iff _ _ _).mpr hs⟩
  · rintro ⟨p, hp, hA⟩
    let : Nonempty (Ultrafilter S) := ⟨p⟩
    obtain ⟨L, hCompact, hL, hpL⟩ :=
      exists_compact_minimalLeftIdeal_of_mem_smallestIdeal Ultrafilter.continuous_mul_left hp
    let U (s : S) : Set (Ultrafilter S) := {q | {t | s * t ∈ A} ∈ q}
    have hCover : L ⊆ ⋃ s : S, U s := by
      intro q hq
      have hrange : range (· * q) = L := principal_eq_of_minimalLeftIdeal hL hq
      have hpRange : p ∈ range (· * q) := hrange.symm ▸ hpL
      obtain ⟨u, rfl⟩ := hpRange
      have hEventually : ∀ᶠ t in ((u * q : Ultrafilter S) : Filter S), t ∈ A := hA
      rw [Ultrafilter.eventually_mul] at hEventually
      obtain ⟨s, hs⟩ := hEventually.exists
      exact mem_iUnion.mpr ⟨s, hs⟩
    obtain ⟨H, hH⟩ := hCompact.elim_finite_subcover U
      (fun s ↦ ultrafilter_isOpen_basic {t | s * t ∈ A}) hCover
    have hWitness {q : Ultrafilter S} (hq : q ∈ L) :
        ∃ s ∈ H, {t | s * t ∈ A} ∈ q := by
      simpa only [mem_iUnion, U, mem_ofPred_eq, exists_prop] using hH hq
    obtain ⟨s, hs, _⟩ := hWitness hpL
    refine ⟨H, ⟨s, hs⟩, thick_iff_exists_ultrafilter.mpr ⟨p, fun a ↦ ?_⟩⟩
    obtain ⟨b, hb, hba⟩ := hWitness (hL.2.1 (pure a) hpL)
    have hBa : {t | b * (a * t) ∈ A} ∈ p := (mem_pure_mul_iff a p {t | b * t ∈ A}).mp hba
    exact mem_of_superset hBa fun _ h ↦ ⟨b, hb, h⟩

/-- A piecewise syndetic set belongs to an ultrafilter in the closure of the smallest
two-sided ideal, and conversely. -/
theorem isPiecewiseSyndetic_iff_exists_mem_closure_smallestIdeal [Nonempty S] {A : Set S} :
    IsPiecewiseSyndetic A ↔ ∃ p ∈ closure (smallestIdeal (Ultrafilter S)), A ∈ p := by
  rw [isPiecewiseSyndetic_iff_exists_mem_smallestIdeal]
  constructor
  · rintro ⟨p, hp, hA⟩
    exact ⟨p, subset_closure hp, hA⟩
  · rintro ⟨p, hp, hA⟩
    have hNeighborhood : {q : Ultrafilter S | A ∈ q} ∈ 𝓝 p :=
      (ultrafilter_isOpen_basic A).mem_nhds hA
    obtain ⟨q, hAq, hq⟩ := mem_closure_iff_nhds.mp hp _ hNeighborhood
    exact ⟨q, hq, hAq⟩

/-- The ultrafilter characterization of thickly syndetic sets from Section 2.5.1. -/
theorem isThicklySyndetic_iff_forall_mem_closure_smallestIdeal [Nonempty S] {A : Set S} :
    IsThicklySyndetic A ↔ ∀ p ∈ closure (smallestIdeal (Ultrafilter S)), A ∈ p := by
  constructor
  · intro h p hp
    by_contra hA
    have hAc : Aᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hA
    obtain ⟨x, hx, hxc⟩ := h Aᶜ
      (isPiecewiseSyndetic_iff_exists_mem_closure_smallestIdeal.mpr ⟨p, hp, hAc⟩)
    exact hxc hx
  · intro h B hB
    obtain ⟨p, hp, hBp⟩ := isPiecewiseSyndetic_iff_exists_mem_closure_smallestIdeal.mp hB
    exact Ultrafilter.nonempty_of_mem (inter_mem (h p hp) hBp)

end Syndetic

section ReturnTimes

variable {S T X : Type*} [Semigroup S] [Nonempty S] [Semigroup T] [TopologicalSpace T]
  [CompactSpace T] [T2Space T] [TopologicalSpace X] [T2Space X]

/-- The compact semigroup return-time argument from Theorem 5.3(ii). The point `z`
absorbs the entire group ideal if evaluation at its identity gives `z`. -/
theorem GroupIdeal.eval_identity_eq_iff_thicklySyndetic (K : GroupIdeal T)
    (continuousLeft : ∀ a : T, Continuous (a * ·))
    (continuousRight : ∀ b : T, Continuous (· * b)) (f : S →ₙ* T) (hDense : DenseRange f)
    (g : T → X) (hg : Continuous g) (z : X)
    (hAbsorb : g K.identity = z → ∀ a ∈ K.carrier, g a = z) :
    g K.identity = z ↔ ∀ U : Set X, IsOpen U → z ∈ U → IsThicklySyndetic {s | g (f s) ∈ U} := by
  constructor
  · intro hZero U hOpen hU
    apply isThicklySyndetic_iff_forall_mem_closure_smallestIdeal.mpr
    intro p hp
    have hLimit := (hg.tendsto _).comp (tendsto_ultrafilterExtend f p)
    have hValue : g (Ultrafilter.extend f p) = z := hAbsorb hZero _
      (K.ultrafilterExtend_mem_of_mem_closure_smallestIdeal continuousLeft continuousRight f
        hDense hp)
    rw [hValue] at hLimit
    exact hLimit.eventually (hOpen.mem_nhds hU)
  · intro hReturn
    obtain ⟨p, hp, hpp⟩ := exists_idempotent_ultrafilter_in_smallestIdeal (S := S)
    have hLimit := (hg.tendsto _).comp
      (K.tendsto_identity_of_idempotent continuousLeft continuousRight f
        hDense (subset_closure hp) hpp)
    have hLimit' : Tendsto (g ∘ f) (p : Filter S) (𝓝 z) := by
      rw [Filter.tendsto_def]
      intro U hU
      obtain ⟨V, hVU, hOpen, hz⟩ := mem_nhds_iff.mp hU
      have hVp := isThicklySyndetic_iff_forall_mem_closure_smallestIdeal.mp
        (hReturn V hOpen hz) p (subset_closure hp)
      exact mem_of_superset hVp fun _ h ↦ hVU h
    exact tendsto_nhds_unique hLimit hLimit'

end ReturnTimes

section WeakOperator

variable {S 𝕜 E : Type*} [Semigroup S] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparatingDual 𝕜 E]

/-- Theorem 5.2(i). For a JdLG-admissible representation of a discrete semigroup, an
idempotent in the closure of the smallest ideal converges in the weak operator topology to
the JdLG projection. Its range is the reversible part and its kernel is the almost weakly
stable part. -/
theorem ultrafilter_limit_eq_jdlg_projection {π : S →ₙ* (E →L[𝕜] E)}
    (hπ : IsJdLGAdmissible π) :
    ∃ e : weakOperatorClosure π, IsMinimalIdempotent e ∧
      (∀ p ∈ closure (smallestIdeal (Ultrafilter S)), p * p = p →
        Tendsto (weakRepresentation π) (p : Filter S) (𝓝 (e : E →WOT[𝕜] E))) ∧
      (∀ x : E, IsReversible (closureAction π) x ↔
        x ∈ LinearMap.range (closureAction π e).toLinearMap) ∧
      ∀ x : E, IsAlmostWeaklyStable (closureAction π) x ↔
        x ∈ LinearMap.ker (closureAction π e).toLinearMap := by
  let : CompactSpace (weakOperatorClosure π) := isCompact_iff_compactSpace.mp hπ.1
  obtain ⟨K, _⟩ := exists_groupIdeal_of_admissible hπ
  refine ⟨K.identity, K.isMinimalIdempotent_identity, ?_, K.reversible_iff_mem_range _,
    K.stable_iff_mem_ker _⟩
  intro p hp hpp
  exact (continuous_subtype_val.tendsto K.identity).comp
    (K.tendsto_identity_of_idempotent continuous_const_mul continuous_mul_const
      (closureInclusion π) (denseRange_closureInclusion π) hp hpp)

/-- Theorem 5.3(ii). An orbit returns to every weak neighborhood of zero on a thickly
syndetic set of times exactly when the vector is almost weakly stable. -/
theorem stable_iff_thicklySyndetic_weak_return [Nonempty S] {π : S →ₙ* (E →L[𝕜] E)}
    (hπ : IsJdLGAdmissible π) (x : E) :
    IsAlmostWeaklyStable (closureAction π) x ↔
      ∀ U : Set (WeakSpace 𝕜 E), IsOpen U → 0 ∈ U →
        IsThicklySyndetic {s | toWeakSpace 𝕜 E (π s x) ∈ U} := by
  let : CompactSpace (weakOperatorClosure π) := isCompact_iff_compactSpace.mp hπ.1
  obtain ⟨K, _⟩ := exists_groupIdeal_of_admissible hπ
  let g (A : weakOperatorClosure π) : WeakSpace 𝕜 E := toWeakSpace 𝕜 E (closureAction π A x)
  have hg : Continuous g := by
    refine WeakBilin.continuous_of_continuous_eval _ fun l ↦ ?_
    exact (ContinuousLinearMapWOT.continuous_dual_apply x l).comp continuous_subtype_val
  have hAbsorb (h : g K.identity = 0) (a : weakOperatorClosure π) (ha : a ∈ K.carrier) :
      g a = 0 := by
    have hx : closureAction π K.identity x = 0 :=
      (toWeakSpace 𝕜 E).injective <| by simpa [g] using h
    rw [← K.mul_identity ha]
    simp [g, map_mul, hx]
  have hReturn := K.eval_identity_eq_iff_thicklySyndetic continuous_const_mul continuous_mul_const
    (closureInclusion π) (denseRange_closureInclusion π)
    g hg 0 hAbsorb
  rw [K.stable_iff_projection_eq_zero (closureAction π) x]
  have hZero : K.projection (closureAction π) x = 0 ↔ g K.identity = 0 := by
    change closureAction π K.identity x = 0 ↔ toWeakSpace 𝕜 E (closureAction π K.identity x) = 0
    rw [← (toWeakSpace 𝕜 E).map_zero, (toWeakSpace 𝕜 E).injective.eq_iff]
  rw [hZero, hReturn]
  rfl

end WeakOperator

end Mixing.JdLGBridge
end

/-! ## Mixing.WeakMixingBridge -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/







/-! # From ultrafilter vanishing to weak mixing

Apply the prior Jacobs–de Leeuw–Glicksberg certificate's Følner criterion to
the weak operator closure of this paper's unitary representation.
-/

section

open Filter MeasureTheory Set
open scoped InnerProductSpace Mixing Topology

namespace Mixing

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Corollary 4 in its singleton form. The ultrafilter itself can be arbitrary. -/
theorem isWeaklyMixing_of_ultrafilterOperator_eq_zero (U : G →* (H ≃ₗᵢ[ℂ] H))
    (p : Ultrafilter G) (hp : ultrafilterOperator U p = 0) :
    IsWeaklyMixing U := by
  classical
  let π := linearRepresentation U
  have hCompact : IsCompact (JdLGBridge.weakOperatorClosure π : Set (H →WOT[ℂ] H)) :=
    weakOperatorClosure_isCompact U
  have hComm (a b : G) : π a * π b = π b * π a := by
    rw [← map_mul, ← map_mul, mul_comm' a b]
  have hAdm := JdLGBridge.admissible_of_commutative hCompact hComm
  let _ : CompactSpace (JdLGBridge.weakOperatorClosure π) := isCompact_iff_compactSpace.mp hCompact
  let _ : MeasurableSpace (JdLGBridge.weakOperatorClosure π) := borel _
  let _ : BorelSpace (JdLGBridge.weakOperatorClosure π) := ⟨rfl⟩
  let _ : MeasurableSpace G := ⊤
  let _ : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩
  intro x F hF
  let ν (n : ℕ) := JdLGBridge.normalizedRestrictedMeasure Measure.count (F n : Set G)
  have hProb (n : ℕ) : IsProbabilityMeasure (ν n) :=
    JdLGBridge.normalizedCountingBlock_probability (F n) (hF.1 n)
  have hFolner : JdLGBridge.LeftFolnerProbabilities ν atTop := by
    apply (JdLGBridge.leftFolnerProbabilities_counting_iff_strongFolner F hF.1 atTop).mpr
    intro a
    refine (hF.2 a).congr' (.of_forall fun n => ?_)
    unfold finsetDensity
    congr 1
    apply congrArg (fun s : Finset G => (s.card : ℝ))
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Set.mem_ofPred_eq,
      not_exists, not_and, ne_eq]
    tauto
  have hStable : JdLGBridge.IsAlmostWeaklyStable (JdLGBridge.closureAction π) x := by
    refine ⟨Ultrafilter.extend (weakClosureInclusion U) p, ?_⟩
    change ultrafilterOperator U p x = 0
    rw [hp, zero_apply]
  have hLim :=
    (JdLGBridge.stable_iff_folnerCoefficientMoments π Measurable.of_discrete ν hProb
      hFolner hAdm x 1 zero_lt_one).mp hStable (InnerProductSpace.toDual ℂ H x)
  have hCoeff (s : G) : InnerProductSpace.toDual ℂ H x (π s x) = ⟪x, U s x⟫_ℂ := rfl
  simpa only [Real.rpow_one, ν, JdLGBridge.integral_normalizedCountingBlock, hCoeff] using hLim

/-- Corollary 4. Every nonempty ultrafilter mixing family forces weak mixing. -/
theorem isWeaklyMixing_of_isUMixing (U : G →* (H ≃ₗᵢ[ℂ] H)) {P : Set (Ultrafilter G)}
    (hP : P.Nonempty) (hU : IsUMixing U P) : IsWeaklyMixing U := by
  obtain ⟨p, hp⟩ := hP
  exact isWeaklyMixing_of_ultrafilterOperator_eq_zero U p (hU p hp)

/-- Proposition 4(ii). Every individual essential ultrafilter tests weak mixing. -/
theorem isWeaklyMixing_iff_ultrafilterOperator_eq_zero_of_essential
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (p : Ultrafilter G) (hp : p ∈ essentialUltrafilters G) :
    IsWeaklyMixing U ↔ ultrafilterOperator U p = 0 :=
  ⟨fun h => isUMixing_essential_of_isWeaklyMixing U h p hp,
    isWeaklyMixing_of_ultrafilterOperator_eq_zero U p⟩

/-- Proposition 4(iii), for a group equipped with a Følner sequence. The
smallest ideal lies in the principal two-sided ideal of any essential ultrafilter. -/
theorem isWeaklyMixing_iff_ultrafilterOperator_eq_zero_of_smallestIdeal_of_folner
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (p : Ultrafilter G) (hp : p ∈ JdLGBridge.smallestIdeal (Ultrafilter G))
    (F : ℕ → Finset G) (hF : IsFolnerSequence F) :
    IsWeaklyMixing U ↔ ultrafilterOperator U p = 0 := by
  refine ⟨fun h => ?_, isWeaklyMixing_of_ultrafilterOperator_eq_zero U p⟩
  have hPos : HasPositiveFolnerDensity (Set.univ : Set G) := by
    refine ⟨F, hF, 1, zero_lt_one, Filter.Eventually.frequently (.of_forall fun n => ?_)⟩
    have hCard : (F n).card ≠ 0 := (hF.1 n).card_ne_zero
    simp [finsetDensity, hCard]
  obtain ⟨q, hq, _⟩ := exists_essentialUltrafilter_mem_of_hasPositiveFolnerDensity hPos
  let I : Set (Ultrafilter G) := {x | ∃ a b : Ultrafilter G, x = a * q * b}
  have hI : JdLGBridge.IsTwoSidedIdeal I := by
    constructor
    · rintro a _ ⟨b, c, rfl⟩
      exact ⟨a * b, c, by simp only [mul_assoc]⟩
    · rintro _ ⟨a, b, rfl⟩ c
      exact ⟨a, b * c, mul_assoc _ _ _⟩
  have hIn : I.Nonempty := ⟨q * q * q, q, q, rfl⟩
  obtain ⟨a, b, heq⟩ := JdLGBridge.smallestIdeal_subset hIn hI hp
  rw [heq, ultrafilterOperator_mul, ultrafilterOperator_mul,
    isUMixing_essential_of_isWeaklyMixing U h q hq, mul_zero, zero_mul]

/-- Proposition 4(iii). Every member of the smallest two-sided ideal of the
Stone–Čech semigroup tests weak mixing on a countable abelian group. -/
theorem isWeaklyMixing_iff_ultrafilterOperator_eq_zero_of_smallestIdeal
    {G : Type*} [CommGroup G] [Countable G] (U : G →* (H ≃ₗᵢ[ℂ] H))
    (p : Ultrafilter G) (hp : p ∈ JdLGBridge.smallestIdeal (Ultrafilter G)) :
    IsWeaklyMixing U ↔ ultrafilterOperator U p = 0 := by
  obtain ⟨F, hF⟩ := exists_isFolnerSequence (G := G)
  exact isWeaklyMixing_iff_ultrafilterOperator_eq_zero_of_smallestIdeal_of_folner U p hp F hF

end Mixing
end

/-! ## Mixing.SpectralWeakMixing -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Wiener's criterion along Følner sequences -/

section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

namespace Mixing

variable {G : Type*} [Group G]

/-- The average of a dual character over a finite block. -/
noncomputable def dualCharacterAverage (F : Finset G) (χ : DiscreteDual G) : ℂ :=
  (∑ g ∈ F, dualCharacters g χ) / (F.card : ℂ)

theorem norm_dualCharacterAverage_le_one (F : Finset G) (χ : DiscreteDual G) :
    ‖dualCharacterAverage F χ‖ ≤ 1 := by
  have hBound : ‖∑ g ∈ F, dualCharacters g χ‖ ≤ (F.card : ℝ) :=
    (norm_sum_le _ _).trans_eq (by
      change (∑ g ∈ F, ‖(dualEvaluation g χ : ℂ)‖) = _
      simp)
  unfold dualCharacterAverage
  rw [norm_div, Complex.norm_natCast]
  exact div_le_one_of_le₀ hBound (Nat.cast_nonneg _)

theorem folner_leftFolnerProbabilities {F : ℕ → Finset G} (hF : IsFolnerSequence F)
    [MeasurableSpace G] [DiscreteMeasurableSpace G] :
    JdLGBridge.LeftFolnerProbabilities
      (fun n => JdLGBridge.normalizedRestrictedMeasure Measure.count (F n : Set G)) atTop := by
  classical
  apply (JdLGBridge.leftFolnerProbabilities_counting_iff_strongFolner F hF.1 atTop).mpr
  intro a
  refine (hF.2 a).congr' (.of_forall fun n => ?_)
  unfold finsetDensity
  congr 1
  apply congrArg (fun s : Finset G => (s.card : ℝ))
  ext t
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Set.mem_ofPred_eq,
    not_exists, not_and, ne_eq]
  tauto

/-- A nontrivial character has zero mean along every Følner sequence. -/
theorem tendsto_dualCharacterAverage_zero {F : ℕ → Finset G} (hF : IsFolnerSequence F)
    (χ : DiscreteDual G) (hχ : χ ≠ 1) :
    Tendsto (fun n => dualCharacterAverage (F n) χ) atTop (𝓝 0) := by
  classical
  let _ : TopologicalSpace G := ⊥
  let _ : MeasurableSpace G := ⊤
  let _ : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩
  let c (g : G) : ℂ := (χ g : Circle)
  have hne : ∃ a : G, c a ≠ 1 := by
    by_contra! hh
    apply hχ
    apply PontryaginDual.ext
    intro g
    apply Subtype.ext
    exact hh g
  obtain ⟨a, ha⟩ := hne
  let D (n : ℕ) : ℂ := ((∑ g ∈ F n, c (a * g)) / ((F n).card : ℂ)) - dualCharacterAverage (F n) χ
  have hD (n : ℕ) : D n = (c a - 1) * dualCharacterAverage (F n) χ := by
    have hMul (g : G) : c (a * g) = c a * c g := by
      change ((χ (a * g) : Circle) : ℂ) = _
      rw [map_mul, Circle.coe_mul]
    change ((∑ g ∈ F n, c (a * g)) / ((F n).card : ℂ)) - dualCharacterAverage (F n) χ = _
    rw [sub_mul, one_mul]
    congr 1
    change (∑ g ∈ F n, c (a * g)) / ((F n).card : ℂ) =
      c a * ((∑ g ∈ F n, c g) / ((F n).card : ℂ))
    simp only [hMul]
    rw [← Finset.mul_sum, mul_div_assoc]
  have hFol := folner_leftFolnerProbabilities hF
  have hBoundRe (g : G) : ‖(c g).re‖ ≤ 1 :=
    (Complex.abs_re_le_norm (c g)).trans_eq (Circle.norm_coe (χ g))
  have hBoundIm (g : G) : ‖(c g).im‖ ≤ 1 :=
    (Complex.abs_im_le_norm (c g)).trans_eq (Circle.norm_coe (χ g))
  have hre (n : ℕ) : (D n).re =
      (∑ g ∈ F n, (c (a * g)).re) / (F n).card - (∑ g ∈ F n, (c g).re) / (F n).card := by
    simp only [D, dualCharacterAverage, Complex.sub_re, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
    exact congrArg₂ (· - ·)
      (congrArg (fun r : ℝ => r / (F n).card) (map_sum Complex.reCLM _ _))
      (congrArg (fun r : ℝ => r / (F n).card) (map_sum Complex.reCLM _ _))
  have him (n : ℕ) : (D n).im =
      (∑ g ∈ F n, (c (a * g)).im) / (F n).card - (∑ g ∈ F n, (c g).im) / (F n).card := by
    simp only [D, dualCharacterAverage, Complex.sub_im, ← Complex.ofReal_natCast, Complex.div_ofReal_im]
    exact congrArg₂ (· - ·)
      (congrArg (fun r : ℝ => r / (F n).card) (map_sum Complex.imCLM _ _))
      (congrArg (fun r : ℝ => r / (F n).card) (map_sum Complex.imCLM _ _))
  have hLim : Tendsto D atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hFol a (ε / 2) (half_pos hε)] with n hn
    have hr := hn (fun g => (c g).re) Measurable.of_discrete hBoundRe
    have hi := hn (fun g => (c g).im) Measurable.of_discrete hBoundIm
    simp only [JdLGBridge.integral_normalizedCountingBlock] at hr hi
    rw [dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    rw [hre, him]
    exact (add_lt_add hr hi).trans_eq (add_halves ε)
  have hc : c a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have h := (tendsto_const_nhds (x := (c a - 1)⁻¹)).mul hLim
  rw [mul_zero] at h
  simpa only [hD, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h


section MeanSquares

variable [Countable G]

theorem integral_dualCharProduct_eq_norm_sq (μ : Measure (DiscreteDual G)) [IsFiniteMeasure μ]
    (g : G) :
    (∫ z : DiscreteDual G × DiscreteDual G, dualCharacters g (z.1 * z.2⁻¹) ∂μ.prod μ) =
      Complex.ofReal (‖spectralFourier μ g‖ ^ 2) := by
  let _ : TopologicalSpace G := ⊥
  calc
    _ = ∫ z : DiscreteDual G × DiscreteDual G,
      (dualCharacters g z.1) * conj (dualCharacters g z.2) ∂μ.prod μ := by
      apply integral_congr_ae
      exact .of_forall fun z => by
        change ((z.1 g * (z.2 g)⁻¹ : Circle) : ℂ) = ((z.1 g : Circle) : ℂ) * conj ((z.2 g : Circle) : ℂ)
        rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
    _ = (∫ χ, dualCharacters g χ ∂μ) * ∫ χ, conj (dualCharacters g χ) ∂μ :=
      integral_prod_mul (μ := μ) (ν := μ) (fun χ => dualCharacters g χ)
        (fun χ => conj (dualCharacters g χ))
    _ = _ := by
      rw [integral_conj]
      change spectralFourier μ g * conj (spectralFourier μ g) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Wiener's atomless direction: squared Fourier coefficients have zero
average along every Følner sequence. -/
theorem tendsto_mean_square_spectralFourier_zero {F : ℕ → Finset G} (hF : IsFolnerSequence F)
    (μ : Measure (DiscreteDual G)) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Tendsto (fun n => (∑ g ∈ F n, ‖spectralFourier μ g‖ ^ 2) / (F n).card) atTop (𝓝 0) := by
  let _ : TopologicalSpace G := ⊥
  let f (n : ℕ) (z : DiscreteDual G × DiscreteDual G) :=
    dualCharacterAverage (F n) (z.1 * z.2⁻¹)
  have hCont (n : ℕ) : Continuous (f n) := by
    apply Continuous.div_const
    apply continuous_finsetSum
    intro g _
    exact (dualCharacters g).continuous.comp (continuous_fst.mul continuous_snd.inv)
  have hDiag : (μ.prod μ) {z : DiscreteDual G × DiscreteDual G | z.1 = z.2} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have he (χ : DiscreteDual G) :
        Prod.mk χ ⁻¹' {z : DiscreteDual G × DiscreteDual G | z.1 = z.2} = {χ} := by
      ext ψ
      exact eq_comm
    simp only [he, measure_singleton, lintegral_zero]
  have hAe : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
    simpa only [ae_iff, Ne, not_not] using hDiag
  have ht : Tendsto (fun n => ∫ z, f n z ∂μ.prod μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := μ.prod μ) (fun _ => (1 : ℝ))
        (fun n => (hCont n).aestronglyMeasurable) (integrable_const _)
        (fun n => .of_forall fun z => norm_dualCharacterAverage_le_one _ _)
        (hAe.mono fun z hz => tendsto_dualCharacterAverage_zero hF _
          (fun h => hz (mul_inv_eq_one.mp h)))
  have hInt (g : G) : Integrable (fun z : DiscreteDual G × DiscreteDual G =>
      dualCharacters g (z.1 * z.2⁻¹)) (μ.prod μ) := by
    exact ((dualCharacters g).continuous.comp (continuous_fst.mul continuous_snd.inv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRe (n : ℕ) : (∫ z, f n z ∂μ.prod μ).re =
      (∑ g ∈ F n, ‖spectralFourier μ g‖ ^ 2) / (F n).card := by
    have hIntSum := integral_finsetSum (μ := μ.prod μ) (s := F n) (fun g _ => hInt g)
    have he : (∫ z, f n z ∂μ.prod μ) =
        (∑ g ∈ F n, (Complex.ofReal (‖spectralFourier μ g‖ ^ 2))) / ((F n).card : ℂ) := by
      unfold f dualCharacterAverage
      simp only [div_eq_inv_mul]
      rw [integral_const_mul]
      rw [hIntSum]
      simp only [integral_dualCharProduct_eq_norm_sq]
    rw [he, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
    congr 1
    exact (map_sum Complex.reCLM _ _).trans (Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _)
  have h' := (Complex.continuous_re.tendsto (0 : ℂ)).comp ht
  simpa only [Function.comp_def, hRe, Complex.zero_re] using h'

end MeanSquares

section WeakMixing

variable [Countable G] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

theorem isWeaklyMixing_of_all_vector_measures_atomless [IsMulCommutative G]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (h : ∀ x : H, NullSingletonClass (dualVectorSpectralMeasure U x)) :
    IsWeaklyMixing U := by
  intro x F hF
  let _ := h x
  let μ := dualVectorSpectralMeasure U x
  have hSq (E : ℕ → Finset G) (hE : IsFolnerSequence E) :
      Tendsto (fun n => (∑ g ∈ E n, ‖⟪x, U g x⟫_ℂ‖ ^ 2) / (E n).card) atTop (𝓝 0) := by
    simpa only [μ, spectralFourier_dualVectorSpectralMeasure] using
      tendsto_mean_square_spectralFourier_zero hE μ
  have hbound (g : G) : ‖⟪x, U g x⟫_ℂ‖ ≤ ‖x‖ * ‖x‖ := by
    simpa only [(U g).norm_map] using norm_inner_le_norm x (U g x)
  apply tendsto_zero_average_of_finsetDensity_threshold_zero (fun _ => norm_nonneg _) hbound hF.1
  intro δ hδ
  by_contra hn
  have hPos : HasPositiveFolnerDensity {g | δ ≤ ‖⟪x, U g x⟫_ℂ‖} :=
    ⟨F, hF, not_tendsto_finsetDensity_zero_iff.mp hn⟩
  have hSet : {g | δ ^ 2 ≤ ‖⟪x, U g x⟫_ℂ‖ ^ 2} = {g | δ ≤ ‖⟪x, U g x⟫_ℂ‖} := by
    ext g
    exact sq_le_sq₀ hδ.le (norm_nonneg _)
  rw [← hSet] at hPos
  obtain ⟨E, hE, hFail⟩ := not_tendsto_zero_of_hasPositiveFolnerDensity
    (fun _ => sq_nonneg _) (sq_pos_of_pos hδ) hPos
  exact hFail (hSq E hE)

theorem isWeaklyMixing_iff_all_vector_measures_atomless
    {G : Type*} [CommGroup G] [Countable G] (U : G →* (H ≃ₗᵢ[ℂ] H)) :
    IsWeaklyMixing U ↔ ∀ x : H, NullSingletonClass (dualVectorSpectralMeasure U x) := by
  refine ⟨fun h x => ?_, isWeaklyMixing_of_all_vector_measures_atomless U⟩
  obtain ⟨F, hF⟩ := exists_isFolnerSequence (G := G)
  have hPos : HasPositiveFolnerDensity (Set.univ : Set G) := by
    refine ⟨F, hF, 1, zero_lt_one, Filter.Eventually.frequently (.of_forall fun n => ?_)⟩
    have hCard : (F n).card ≠ 0 := (hF.1 n).card_ne_zero
    simp [finsetDensity, hCard]
  obtain ⟨p, hp, _⟩ := exists_essentialUltrafilter_mem_of_hasPositiveFolnerDensity hPos
  have hz := isUMixing_essential_of_isWeaklyMixing U h p hp
  let _ := vectorSpectralMeasure_noAtoms_of_ultrafilterOperator_apply_eq_zero U x p
    (show ultrafilterOperator U p x = 0 by rw [hz, zero_apply])
  constructor
  intro χ
  rw [dualVectorSpectralMeasure, Measure.map_apply (spectralPointDual_continuous U).measurable
    (measurableSet_singleton _)]
  exact (Set.subsingleton_singleton.preimage (spectralPointDual_injective U)).measure_zero _

/-- Theorem 6.1(i) in the positive maximal spectral measure class. -/
theorem theorem6_1_i_equivalent_positiveMeasureClass
    {G : Type*} [CommGroup G] [Countable G] (U : G →* (H ≃ₗᵢ[ℂ] H))
    (x : H) (hx : IsMaximalSpectralVector U x) :
    IsWeaklyMixing U ↔
      ∀ (ν : Measure (DiscreteDual G)) [IsFiniteMeasure ν],
        ν ≪ dualVectorSpectralMeasure U x → dualVectorSpectralMeasure U x ≪ ν → NullSingletonClass ν := by
  rw [isWeaklyMixing_iff_all_vector_measures_atomless U]
  constructor
  · intro h ν _ hν _
    let _ := h x
    exact ⟨fun _ => hν (measure_singleton _)⟩
  · intro h y
    let σ := dualVectorSpectralMeasure U x
    let _ := @h σ _ (Measure.AbsolutelyContinuous.refl σ) (Measure.AbsolutelyContinuous.refl σ)
    exact ⟨fun _ => hx y (measure_singleton _)⟩

end WeakMixing

end Mixing
end

/-! ## Mixing.SpectralTypeTheorem -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # The spectral characterization of mixing -/

section

open Filter MeasureTheory Set TopologicalSpace
open scoped Mixing Topology

namespace Mixing

variable {G H : Type*} [CommGroup G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]

variable (U : G →* (H ≃ₗᵢ[ℂ] H))

/-- The finite positive representatives of the maximal spectral type. -/
def maximalSpectralType : Set (Measure (DiscreteDual G)) :=
  {ν | IsFiniteMeasure ν ∧ ∃ x : H, IsMaximalSpectralVector U x ∧
    ν ≪ dualVectorSpectralMeasure U x ∧ dualVectorSpectralMeasure U x ≪ ν}

theorem maximalSpectralType_nonempty : (maximalSpectralType U).Nonempty := by
  obtain ⟨x, hx⟩ := exists_isMaximalSpectralVector U
  let σ := dualVectorSpectralMeasure U x
  exact ⟨σ, inferInstance, x, hx, Measure.AbsolutelyContinuous.refl σ, Measure.AbsolutelyContinuous.refl σ⟩

/-- Theorem 6.1(i). Weak mixing is equivalent to continuity of the maximal spectral type. -/
theorem theorem6_1_i [Countable G] :
    IsWeaklyMixing U ↔ ∀ ν ∈ maximalSpectralType U, NullSingletonClass ν := by
  constructor
  · rintro h ν ⟨hFinite, x, hx, hν, hν'⟩
    have hClass := (theorem6_1_i_equivalent_positiveMeasureClass U x hx).mp h
    exact @hClass ν hFinite hν hν'
  · intro h
    obtain ⟨x, hx⟩ := exists_isMaximalSpectralVector U
    apply (theorem6_1_i_equivalent_positiveMeasureClass U x hx).mpr
    intro ν hFinite hν hν'
    exact h ν ⟨hFinite, x, hx, hν, hν'⟩

/-- Theorem 6.1(ii). An ultrafilter mixing representation has ultrafilter
mixing Fourier transforms on the whole maximal spectral type. -/
theorem theorem6_1_ii (P : Set (Ultrafilter G)) :
    IsUMixing U P ↔ ∀ ν ∈ maximalSpectralType U, ∀ p ∈ P, ∀ q : Ultrafilter G,
      Tendsto (spectralFourier ν) ((q * p : Ultrafilter G) : Filter G) (𝓝 0) := by
  constructor
  · rintro h ν ⟨hFinite, x, hx, hν, hν'⟩
    have hClass := (theorem6_1_ii_equivalent_positiveMeasureClass U P x hx).mp h
    exact @hClass ν hFinite hν hν'
  · intro h
    obtain ⟨x, hx⟩ := exists_isMaximalSpectralVector U
    apply (theorem6_1_ii_equivalent_positiveMeasureClass U P x hx).mpr
    intro ν hFinite hν hν'
    exact h ν ⟨hFinite, x, hx, hν, hν'⟩

/-- Theorem 6.1(iii). Strong mixing is equivalent to the Rajchman condition
on the maximal spectral type. -/
theorem theorem6_1_iii :
    IsStronglyMixing U ↔ ∀ ν ∈ maximalSpectralType U, Tendsto (spectralFourier ν) cofinite (𝓝 0) := by
  constructor
  · rintro h ν ⟨hFinite, x, hx, hν, hν'⟩
    have hClass := (theorem6_1_iii_equivalent_positiveMeasureClass U x hx).mp h
    exact @hClass ν hFinite hν hν'
  · intro h
    obtain ⟨x, hx⟩ := exists_isMaximalSpectralVector U
    apply (theorem6_1_iii_equivalent_positiveMeasureClass U x hx).mpr
    intro ν hFinite hν hν'
    exact h ν ⟨hFinite, x, hx, hν, hν'⟩

/-- Theorem 6.1(iv), taking the reference measure to be Haar measure. -/
theorem theorem6_1_iv (reference : Measure (DiscreteDual G)) :
    (∀ y : H, dualVectorSpectralMeasure U y ≪ reference) ↔
      ∀ ν ∈ maximalSpectralType U, ν ≪ reference := by
  constructor
  · rintro h ν ⟨hFinite, x, hx, hν, hν'⟩
    have hClass := (theorem6_1_iv_equivalent_positiveMeasureClass U reference x hx).mp h
    exact @hClass ν hFinite hν hν'
  · intro h
    obtain ⟨x, hx⟩ := exists_isMaximalSpectralVector U
    apply (theorem6_1_iv_equivalent_positiveMeasureClass U reference x hx).mpr
    intro ν hFinite hν hν'
    exact h ν ⟨hFinite, x, hx, hν, hν'⟩

end Mixing
end

/-! ## Witness.Generation -/

/-! Consequences of the full weak limit, including Hilbert-space
generation (not merely generation of the sigma-field). -/
section
noncomputable section
namespace Witness
open Filter MeasureTheory Mixing
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : Set ℕ} {U : Rep H} {V : H ≃ₗᵢ[ℂ] H} {p : Ultrafilter ZZ}

theorem atTime_inj : Function.Injective atTime :=
  fun _ _ e => Int.ofNat_inj.mp (Multiplicative.ofAdd.injective e)

theorem UnboundedTimes.neBot (h : UnboundedTimes S) : (times S).NeBot := by
  have hS : S.Infinite := by
    intro hf
    obtain ⟨N,hN⟩ := hf.bddAbove
    obtain ⟨n,hn,hg⟩ := h.2 N
    exact hg.not_ge (hN hn)
  have hi := hS.image atTime_inj.injOn
  refine inf_principal_neBot_iff.mpr ?_
  intro B hB
  by_contra h'
  have sub : atTime '' S ⊆ Bᶜ := fun n hn h => h' ⟨n,h,hn⟩
  exact hi ((mem_cofinite.mp hB).subset sub)

theorem Equation14.identify (h : Equation14 U V S) (hp : (p : Filter ZZ) ≤ times S)
    (y : H) : ultrafilterOperator U p y = V (average U y) := by
  apply ext_inner_left ℂ
  intro x
  exact tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff U p x y) ((h x y).mono_left hp)

theorem Equation14.injective (h : Equation14 U V S) (hp : (p : Filter ZZ) ≤ times S) :
    Function.Injective (ultrafilterOperator U p) := by
  intro x y hxy
  rw [h.identify hp,h.identify hp] at hxy
  exact average_injective U (V.injective hxy)

theorem Equation14.generated (h : Equation14 U V S)
    (hp : p ∈ freeUltrafilters ZZ) (hs : atTime '' S ∈ p) :
    IsUGenerated U {p} := by
  rw [isUGenerated_iff,Submodule.eq_bot_iff]
  intro x hx
  have hi := h.injective (p := p) (le_inf hp (le_principal_iff.mpr hs))
  simp only [mixingSubspace,Submodule.mem_iInf,LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe] at hx
  exact hi ((hx ⟨p,rfl⟩).trans (map_zero _).symm)

theorem Equation14.disjoint (h : Equation14 U V S) (hs : UnboundedTimes S)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (W : Rep K) (hw : IsStronglyMixing W) : SpectrallyDisjoint U W := by
  have _ := hs.neBot
  let q := Ultrafilter.of (times S)
  have hq : (q : Filter ZZ) ≤ times S := Ultrafilter.of_le _
  exact spectrallyDisjoint_of_ultrafilterOperator_injective U W q (h.injective hq)
    ((isStronglyMixing_iff_isUMixing_free W).mp hw q (hq.trans inf_le_left))

end Witness
end
end

/-! ## Mixing.CyclicIntertwiner -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/







/-! # A cyclic intertwiner from matching matrix coefficients -/

section

open scoped InnerProductSpace Topology

namespace Mixing

variable {G H K : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] in
private theorem orbit_inner_eq_diagonal (U : G →* (H ≃ₗᵢ[ℂ] H)) (x : H) (i j : G) :
    ⟪U i x, U j x⟫_ℂ = ⟪x, U (i⁻¹ * j) x⟫_ℂ := by
  calc
    _ = ⟪U i⁻¹ (U i x), U i⁻¹ (U j x)⟫_ℂ := ((U i⁻¹).inner_map_map _ _).symm
    _ = _ := by
      change ⟪(U i⁻¹ * U i) x, (U i⁻¹ * U j) x⟫_ℂ = _
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one]
      rfl

omit [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] in
private theorem orbit_linearCombination_shift (U : G →* (H ≃ₗᵢ[ℂ] H)) (x : H)
    (g : G) (a : G →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun j ↦ U j x) (Finsupp.mapDomain (fun j ↦ g * j) a) =
      U g (Finsupp.linearCombination ℂ (fun j ↦ U j x) a) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finsupp.mapDomain_add, ha, hb]
  | single j c =>
    rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, map_smul, map_mul]
    rfl

/-- The cyclic space of `y` embeds isometrically in the other representation
when its generator has the same diagonal matrix coefficients as `x`. -/
theorem exists_cyclicIntertwiningIsometry_of_equal_diagonal_coefficients
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : G →* (K ≃ₗᵢ[ℂ] K))
    (x : H) (y : K)
    (h : ∀ g, ⟪x, U g x⟫_ℂ = ⟪y, V g y⟫_ℂ) :
      ∃ J : (cyclicClosedSubmodule V y).toSubmodule →ₗᵢ[ℂ] H,
        Intertwines (unitarySubmoduleAction V _ (cyclicClosedSubmodule_invariant V y))
          U J.toContinuousLinearMap ∧ J ⟨y, mem_cyclicClosedSubmodule V y⟩ = x := by
  let A := Finsupp.linearCombination ℂ (fun g ↦ V g y)
  let B := Finsupp.linearCombination ℂ (fun g ↦ U g x)
  let W := (cyclicClosedSubmodule V y).toSubmodule
  have hWA : W = A.range.topologicalClosure := by
    change (Submodule.span ℂ (Set.range (fun g ↦ V g y))).topologicalClosure = _
    rw [show A.range = _ from Finsupp.range_linearCombination ℂ]
  let e : (G →₀ ℂ) →ₗ[ℂ] W := A.codRestrict W
    (fun a ↦ hWA.symm ▸ A.range.le_topologicalClosure (LinearMap.mem_range_self A a))
  have hWclosed : IsClosed (W : Set K) := (cyclicClosedSubmodule V y).isClosed
  let _ : CompleteSpace W := hWclosed.completeSpace_coe
  have heDense : DenseRange e := by
    intro v
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hv : (v : K) ∈ closure (A.range : Set K) := by
      rw [← Submodule.topologicalClosure_coe, ← hWA]
      exact v.property
    obtain ⟨a, ha, hv⟩ := Metric.mem_closure_iff.mp hv ε hε
    obtain ⟨c, rfl⟩ := ha
    exact ⟨e c, ⟨c, rfl⟩, hv⟩
  have hnorm (a : G →₀ ℂ) : ‖B a‖ = ‖e a‖ := by
    change ‖B a‖ = ‖A a‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    congr 1
    simp only [A, B, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
      inner_sum, inner_smul_left, inner_smul_right, orbit_inner_eq_diagonal, h]
  let J := B.extendOfIsometry heDense hnorm
  have hJ (a : G →₀ ℂ) : J (e a) = B a := LinearMap.extendOfIsometry_eq _ _ _ a
  have hW : IsInvariantSubmodule V W := cyclicClosedSubmodule_invariant V y
  let Vw := unitarySubmoduleAction V W hW
  have hJV : Intertwines Vw U J.toContinuousLinearMap := by
    intro g w
    have he (a : G →₀ ℂ) :
        Vw g (e a) = e (Finsupp.mapDomain (fun j ↦ g * j) a) := by
      apply Subtype.ext
      change V g (A a) = A (Finsupp.mapDomain (fun j ↦ g * j) a)
      exact (orbit_linearCombination_shift V y g a).symm
    have hEq : (fun z ↦ J (Vw g z)) ∘ e = (fun z ↦ U g (J z)) ∘ e := by
      funext a
      change J (Vw g (e a)) = U g (J (e a))
      rw [he, hJ, hJ]
      exact orbit_linearCombination_shift U x g a
    exact congrFun (heDense.equalizer (J.continuous.comp (Vw g).continuous)
      ((U g).continuous.comp J.continuous) hEq) w
  refine ⟨J, hJV, ?_⟩
  have heOne : (⟨y, mem_cyclicClosedSubmodule V y⟩ : W) = e (Finsupp.single 1 1) := by
    apply Subtype.ext
    change y = A (Finsupp.single 1 1)
    simp [A, Finsupp.linearCombination_single]
  rw [heOne, hJ]
  simp [B, Finsupp.linearCombination_single]

/-- Matching diagonal coefficients of nonzero generators give a nonzero
bounded intertwiner between the ambient representations. -/
theorem not_spectrallyDisjoint_of_equal_diagonal_coefficients
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : G →* (K ≃ₗᵢ[ℂ] K))
    (x : H) (y : K) (hx : x ≠ 0)
    (h : ∀ g, ⟪x, U g x⟫_ℂ = ⟪y, V g y⟫_ℂ) :
      ¬ SpectrallyDisjoint U V := by
  obtain ⟨J, hJV, hJy⟩ := exists_cyclicIntertwiningIsometry_of_equal_diagonal_coefficients U V x y h
  let W := (cyclicClosedSubmodule V y).toSubmodule
  let : CompleteSpace W := (cyclicClosedSubmodule V y).isClosed.completeSpace_coe
  have hW : IsInvariantSubmodule V W := cyclicClosedSubmodule_invariant V y
  let Vw := unitarySubmoduleAction V W hW
  let P := W.subtypeL.adjoint
  have hP : Intertwines V Vw P := (intertwines_unitarySubmoduleAction V W hW).adjoint
  let F := J.toContinuousLinearMap.comp P
  have hF : Intertwines V U F := by
    intro g z
    change J (P (V g z)) = U g (J (P z))
    rw [hP g z]
    exact hJV g (P z)
  let yW : W := ⟨y, mem_cyclicClosedSubmodule V y⟩
  have hPy : P y = yW := by
    apply ext_inner_left ℂ
    intro w
    change ⟪w, W.subtypeL.adjoint y⟫_ℂ = ⟪w, yW⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hFy : F y = x := by
    change J (P y) = x
    rw [hPy]
    exact hJy
  intro hdisj
  have hf0 := hdisj F hF
  rw [hf0, zero_apply] at hFy
  exact hx hFy.symm

end Mixing
end

/-! ## Mixing.SpectralTypeDisjointness -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/










/-! # Spectral disjointness and the maximal spectral measures -/

section

open Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace Mixing Topology

namespace Mixing

variable {G H K : Type*} [CommGroup G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : G →* (K ≃ₗᵢ[ℂ] K))

/-- The image of a vector under an intertwiner has the same spectral measure
as the image under the positive factor of that intertwiner. -/
theorem dualVectorSpectralMeasure_intertwiner_eq (J : H →L[ℂ] K)
    (hJ : Intertwines U V J) (x : H) :
    dualVectorSpectralMeasure V (J x) =
      dualVectorSpectralMeasure U (CFC.sqrt (J.adjoint.comp J) x) := by
  let A := J.adjoint.comp J
  let B := CFC.sqrt A
  have hA : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.mpr J.isPositive_adjoint_comp_self
  have hBsa : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)
  have hBsq : B * B = A := CFC.sqrt_mul_sqrt_self A hA
  have hComm (g : G) : Commute A (linearRepresentation U g) := by
    show A * linearRepresentation U g = linearRepresentation U g * A
    ext z
    change J.adjoint (J (U g z)) = U g (J.adjoint (J z))
    rw [hJ g z, hJ.adjoint g (J z)]
  have hBComm (g : G) : Commute B (linearRepresentation U g) := by
    dsimp only [B]
    rw [CFC.sqrt_eq_real_sqrt A hA]
    exact (hComm g).cfcₙ_real Real.sqrt
  apply eq_of_spectralFourier_eq
  intro g
  rw [spectralFourier_dualVectorSpectralMeasure, spectralFourier_dualVectorSpectralMeasure]
  change ⟪J x, V g (J x)⟫_ℂ = ⟪B x, U g (B x)⟫_ℂ
  have hCommx : B (U g x) = U g (B x) :=
    DFunLike.congr_fun (hBComm g).eq x
  calc
    _ = ⟪J x, J (U g x)⟫_ℂ := by rw [hJ]
    _ = ⟪x, A (U g x)⟫_ℂ := (J.adjoint_inner_right _ _).symm
    _ = ⟪x, B (B (U g x))⟫_ℂ := by rw [← hBsq]; rfl
    _ = ⟪x, B (U g (B x))⟫_ℂ := by rw [hCommx]
    _ = _ := by
      have h := B.adjoint_inner_right x (U g (B x))
      rw [show B.adjoint = B from hBsa.star_eq] at h
      exact h

set_option maxHeartbeats 1200000 in
omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- Matrix coefficients in the cyclic spectral representation are weighted
integrals with weight equal to the squared modulus of the input vector. -/
theorem inner_cyclicSpectralIsometry_diag (x : H) (g : G)
    (w : Lp ℂ 2 (vectorSpectralMeasure U x)) :
    ⟪cyclicSpectralIsometry U x w, U g (cyclicSpectralIsometry U x w)⟫_ℂ =
      ∫ z, conj (w z) * (spectralCoefficient U g z * w z) ∂vectorSpectralMeasure U x := by
  let μ := vectorSpectralMeasure U x
  let f := spectralCoefficient U g
  have hf : MemLp f ∞ μ := MemLp.of_bound f.continuous.aestronglyMeasurable 1
    (.of_forall fun z => by simp [f, spectralCoefficient_apply, Circle.norm_coe])
  let a := hf.toLp f
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun b => a • b
      map_add' := Lp.add_smul a
      map_smul' := fun c b => (Lp.smul_comm c a b).symm }
  let M := L.mkContinuous ‖a‖ (fun b => Lp.norm_smul_le (r := 2) a b)
  let C := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  let E := cyclicSpectralIsometry U x
  have hD := ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ ENNReal.ofNat_ne_top
  have hM (b : C(RepresentationSpectrum U, ℂ)) : M (C b) = C (f * b) := by
    apply Lp.ext
    change (a • C b : Lp ℂ 2 μ) =ᵐ[μ] C (f * b)
    filter_upwards [Lp.coeFn_lpSMul (r := 2) a (C b), hf.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ b,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f * b)] with z hz ha hb hc
    rw [hz, hc]
    change a z * (C b) z = f z * b z
    exact congrArg₂ (· * ·) ha hb
  have hE : (fun b => E (M b)) ∘ C = (fun b => U g (E b)) ∘ C := by
    funext b
    change cyclicSpectralIsometry U x (M (C b)) = U g (cyclicSpectralIsometry U x (C b))
    rw [hM, cyclicSpectralIsometry_toLp, cyclicSpectralIsometry_toLp, map_mul]
    change spectralCalculus U f (spectralCalculus U b x) = U g (spectralCalculus U b x)
    rw [show spectralCalculus U f = linearRepresentation U g from spectralCalculus_spectralCoefficient U g]
    rfl
  have hEw : E (M w) = U g (E w) := congrFun
    (hD.equalizer (E.continuous.comp M.continuous) ((U g).continuous.comp E.continuous) hE) w
  change ⟪E w, U g (E w)⟫_ℂ = _
  rw [← hEw, E.inner_map_map, L2.inner_def]
  apply integral_congr_ae
  have hMw := Lp.coeFn_lpSMul (r := 2) a w
  filter_upwards [hMw, hf.coeFn_toLp] with z hz ha
  change inner ℂ (w z) ((a • w : Lp ℂ 2 μ) z) = _
  rw [hz, RCLike.inner_apply']
  change conj (w z) * (a z * w z) = conj (w z) * (f z * w z)
  rw [ha]

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- Every finite positive measure dominated by a vector spectral measure is
itself a vector spectral measure in the same representation. -/
theorem exists_dualVectorSpectralMeasure_eq_of_ac [Countable G] (x : H) (ν : Measure (DiscreteDual G))
    [IsFiniteMeasure ν] (hν : ν ≪ dualVectorSpectralMeasure U x) :
    ∃ y : H, dualVectorSpectralMeasure U y = ν := by
  let μ := vectorSpectralMeasure U x
  let σ := dualVectorSpectralMeasure U x
  let e := spectralPointDual U
  let ρ (χ : DiscreteDual G) := (ν.rnDeriv σ χ).toReal
  let w (z : RepresentationSpectrum U) : ℂ := Real.sqrt (ρ (e z))
  have he : Measurable e := (spectralPointDual_continuous U).measurable
  have hρ : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hwm : Measurable w := Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp (hρ.comp he))
  have hw_sq (z : RepresentationSpectrum U) : ‖w z‖ ^ 2 = ρ (e z) := by
    rw [show ‖w z‖ = |Real.sqrt (ρ (e z))| from Complex.norm_real _,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg]
  have hw : MemLp w 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hwm.aestronglyMeasurable).mpr
    simp only [hw_sq]
    change Integrable ((fun χ => (ν.rnDeriv σ χ).toReal) ∘ e) μ
    exact (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := σ)).comp_measurable he
  let v := hw.toLp w
  refine ⟨cyclicSpectralIsometry U x v, eq_of_spectralFourier_eq _ _ ?_⟩
  intro g
  rw [spectralFourier_dualVectorSpectralMeasure, inner_cyclicSpectralIsometry_diag]
  have hIntegrand : (fun z => conj (v z) * (spectralCoefficient U g z * v z)) =ᵐ[μ]
      fun z => (ρ (e z) : ℂ) * (dualEvaluation g (e z) : ℂ) := by
    filter_upwards [hw.coeFn_toLp] with z hz
    change v z = w z at hz
    rw [hz]
    have hStar : conj (w z) = w z := Complex.conj_ofReal _
    rw [hStar]
    change w z * ((dualEvaluation g (e z) : ℂ) * w z) = _
    have hSquare : w z * w z = (ρ (e z) : ℂ) := by
      rw [show w z = (Real.sqrt (ρ (e z)) : ℂ) from rfl, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ENNReal.toReal_nonneg]
    calc
      _ = (w z * w z) * (dualEvaluation g (e z) : ℂ) := by ring
      _ = _ := by rw [hSquare]
  have hMeas : Measurable fun χ => (ρ χ : ℂ) * (dualEvaluation g χ : ℂ) :=
    (Complex.continuous_ofReal.measurable.comp hρ).mul
      (continuous_subtype_val.comp (dualEvaluation g).continuous).measurable
  calc
    _ = ∫ z, (ρ (e z) : ℂ) * (dualEvaluation g (e z) : ℂ) ∂μ := integral_congr_ae hIntegrand
    _ = ∫ χ, (ρ χ : ℂ) * (dualEvaluation g χ : ℂ) ∂σ :=
      (integral_map he.aemeasurable hMeas.aestronglyMeasurable).symm
    _ = _ := integral_rnDeriv_smul hν

/-- Mutually singular maximal spectral measures exclude all nonzero intertwiners. -/
theorem spectrallyDisjoint_of_maximalSpectralVectors_mutuallySingular
    (x : H) (y : K) (hx : IsMaximalSpectralVector U x) (hy : IsMaximalSpectralVector V y)
    (hSing : dualVectorSpectralMeasure U x ⟂ₘ dualVectorSpectralMeasure V y) :
    SpectrallyDisjoint U V := by
  intro J hJ
  ext z
  have hEq := dualVectorSpectralMeasure_intertwiner_eq V U J hJ z
  have hAc : dualVectorSpectralMeasure U (J z) ≪ dualVectorSpectralMeasure V y := by
    rw [hEq]
    exact hy _
  have hSing' := hSing.mono_ac (hx (J z)) Measure.AbsolutelyContinuous.rfl
  have hZero := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hAc hSing'
  have hMass : dualVectorSpectralMeasure U (J z) univ = 0 := by simp [hZero]
  simp only [dualVectorSpectralMeasure_univ, ENNReal.ofReal_eq_zero] at hMass
  have hz : J z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (J z)])
  simpa only [zero_apply] using hz

/-- The characterization from Section 2.3, expressed using representatives
of the maximal spectral types of the two unitary representations. -/
theorem spectrallyDisjoint_iff_maximalSpectralVectors_mutuallySingular [Countable G]
    (x : H) (y : K) (hx : IsMaximalSpectralVector U x) (hy : IsMaximalSpectralVector V y) :
    SpectrallyDisjoint U V ↔ dualVectorSpectralMeasure U x ⟂ₘ dualVectorSpectralMeasure V y := by
  refine ⟨?_, spectrallyDisjoint_of_maximalSpectralVectors_mutuallySingular U V x y hx hy⟩
  intro hd
  by_contra hn
  let μ := dualVectorSpectralMeasure U x
  let ν := dualVectorSpectralMeasure V y
  let γ := ν.withDensity (μ.rnDeriv ν)
  have hγU : γ ≤ μ := Measure.withDensity_rnDeriv_le μ ν
  let _ : IsFiniteMeasure γ := isFiniteMeasure_of_le μ hγU
  have hγV : γ ≪ ν := withDensity_absolutelyContinuous _ _
  have hγ : γ ≠ 0 := by
    intro h0
    have h := Measure.singularPart_add_rnDeriv μ ν
    change μ.singularPart ν + γ = μ at h
    rw [h0, add_zero] at h
    exact hn ((Measure.singularPart_eq_self).mp h)
  obtain ⟨u, hu⟩ := exists_dualVectorSpectralMeasure_eq_of_ac U x γ (Measure.absolutelyContinuous_of_le hγU)
  obtain ⟨v, hv⟩ := exists_dualVectorSpectralMeasure_eq_of_ac V y γ hγV
  have hu' : u ≠ 0 := by
    intro h0
    apply hγ
    rw [← hu, h0, ← Measure.measure_univ_eq_zero, dualVectorSpectralMeasure_univ]
    simp
  have hCoeff (g : G) : ⟪u, U g u⟫_ℂ = ⟪v, V g v⟫_ℂ := by
    rw [← spectralFourier_dualVectorSpectralMeasure, ← spectralFourier_dualVectorSpectralMeasure, hu, hv]
  exact (not_spectrallyDisjoint_of_equal_diagonal_coefficients U V u v hu' hCoeff) hd

/-- In separable Hilbert spaces spectral disjointness is mutual singularity
of the maximal spectral types. -/
theorem spectrallyDisjoint_iff_maximalSpectralTypes_mutuallySingular [Countable G]
    [SeparableSpace H] [SeparableSpace K] :
    SpectrallyDisjoint U V ↔
      ∀ μ ∈ maximalSpectralType U, ∀ ν ∈ maximalSpectralType V, μ ⟂ₘ ν := by
  constructor
  · rintro h μ ⟨_, x, hx, hμ, _⟩ ν ⟨_, y, hy, hν, _⟩
    exact ((spectrallyDisjoint_iff_maximalSpectralVectors_mutuallySingular U V x y hx hy).mp h).mono_ac hμ hν
  · intro h
    obtain ⟨x, hx⟩ := exists_isMaximalSpectralVector U
    obtain ⟨y, hy⟩ := exists_isMaximalSpectralVector V
    apply (spectrallyDisjoint_iff_maximalSpectralVectors_mutuallySingular U V x y hx hy).mpr
    exact h _ ⟨inferInstance, x, hx, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
      _ ⟨inferInstance, y, hy, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩

end Mixing
end

/-! ## Witness.Singular -/

/-
The vector argument is adapted from Sohail Farhangi, Mixing.SpectralTypeDisjointness
(Apache 2.0), keeping the direction that requires no maximality hypotheses.
-/




section
noncomputable section
namespace Witness
open Mixing MeasureTheory Filter
open scoped InnerProductSpace
variable {S : Set ℕ} {X : Type*} [MeasurableSpace X] {T : System ZZ X}
  {V : Lp ℂ 2 T.measure ≃ₗᵢ[ℂ] Lp ℂ 2 T.measure}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem Equation14.reduced (h : Equation14 T.koopmanRep V S) (hs : UnboundedTimes S)
    (W : Rep K) (hw : IsStronglyMixing W) : SpectrallyDisjoint T.koopmanZeroRep W := by
  have _ := hs.neBot
  let q := Ultrafilter.of (times S)
  have hq : (q : Filter ZZ) ≤ times S := Ultrafilter.of_le _
  have hsub : Intertwines T.koopmanZeroRep T.koopmanRep (meanZero T.measure).subtypeL :=
    fun _ _ => rfl
  refine spectrallyDisjoint_of_ultrafilterOperator_injective T.koopmanZeroRep W q ?_
    ((isStronglyMixing_iff_isUMixing_free W).mp hw q (hq.trans inf_le_left))
  intro x y he
  apply Subtype.ext
  apply h.injective hq
  exact (hsub.ultrafilter q x).symm.trans ((congrArg (meanZero T.measure).subtypeL he).trans
    (hsub.ultrafilter q y))

instance zz_countable : Countable ZZ := (Multiplicative.toAdd (α := ℤ)).injective.countable

theorem vector_singular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : Rep H} {V : Rep K} (hd : SpectrallyDisjoint U V) (x : H) (y : K) :
    dualVectorSpectralMeasure U x ⟂ₘ dualVectorSpectralMeasure V y := by
  by_contra hn
  let μ := dualVectorSpectralMeasure U x
  let ν := dualVectorSpectralMeasure V y
  let γ := ν.withDensity (μ.rnDeriv ν)
  have hγU : γ ≤ μ := Measure.withDensity_rnDeriv_le μ ν
  let _ : IsFiniteMeasure γ := isFiniteMeasure_of_le μ hγU
  have hγV : γ ≪ ν := withDensity_absolutelyContinuous _ _
  have hγ : γ ≠ 0 := by
    intro h0
    have h := Measure.singularPart_add_rnDeriv μ ν
    change μ.singularPart ν + γ = μ at h
    rw [h0, add_zero] at h
    exact hn ((Measure.singularPart_eq_self).mp h)
  obtain ⟨u, hu⟩ := exists_dualVectorSpectralMeasure_eq_of_ac U x γ (Measure.absolutelyContinuous_of_le hγU)
  obtain ⟨v, hv⟩ := exists_dualVectorSpectralMeasure_eq_of_ac V y γ hγV
  have hu' : u ≠ 0 := by
    intro h0
    apply hγ
    rw [← hu, h0, ← Measure.measure_univ_eq_zero, dualVectorSpectralMeasure_univ]
    simp
  have hCoeff (g : ZZ) : ⟪u, U g u⟫_ℂ = ⟪v, V g v⟫_ℂ := by
    rw [← spectralFourier_dualVectorSpectralMeasure, ← spectralFourier_dualVectorSpectralMeasure, hu, hv]
  exact (not_spectrallyDisjoint_of_equal_diagonal_coefficients U V u v hu' hCoeff) hd

theorem Equation14.singular (h : Equation14 T.koopmanRep V S) (hs : UnboundedTimes S)
    (W : Rep K) (hw : IsStronglyMixing W) :
    ∀ μ ∈ maximalSpectralType T.koopmanZeroRep, ∀ ν ∈ maximalSpectralType W, μ ⟂ₘ ν := by
  rintro μ ⟨_,x,_,hx,_⟩ ν ⟨_,y,_,hy,_⟩
  exact (vector_singular (h.reduced hs W hw) x y).mono_ac hx hy
end Witness
end
end

/-! ## Witness.Onto -/

/-! The p-limit is onto, not merely dense. This is a quantitative
version of the Hilbert-space generation conclusion. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Mixing
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : Rep H} {p : Ultrafilter ZZ}

/-- The elementary lower bound gives closed range. Normality of the
integer-action p-limit, via isUGenerated_iff, gives density. -/
theorem onto_of_lower (h : ∀ x, ‖x‖ ≤ 4 * ‖ultrafilterOperator U p x‖) :
    Function.Bijective (ultrafilterOperator U p) := by
  let A := ultrafilterOperator U p
  have ha : AntilipschitzWith 4 A := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    simpa only [NNReal.coe_ofNat] using h (x-y)
  have hc : IsClosed (A.range : Set H) := ha.isClosed_range A.uniformContinuous
  have hd : IsUGenerated U {p} := by
    rw [isUGenerated_iff,Submodule.eq_bot_iff]
    intro x hx
    simp only [mixingSubspace,Submodule.mem_iInf,LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe] at hx
    exact ha.injective ((hx ⟨p,rfl⟩).trans (map_zero A).symm)
  have sub : (⋃ q : ({p} : Set (Ultrafilter ZZ)),
      ((ultrafilterOperator U q).range : Set H)) ⊆ (A.range : Set H) := by
    intro x hx
    obtain ⟨⟨q,hq⟩,hq'⟩ := Set.mem_iUnion.mp hx
    obtain rfl : q = p := hq
    exact hq'
  have hle := (Submodule.span ℂ _).topologicalClosure_minimal
    (Submodule.span_le.mpr sub) hc
  unfold IsUGenerated at hd
  rw [hd] at hle
  exact ⟨ha.injective,fun x => hle (Submodule.mem_top : x ∈ ⊤)⟩

def InverseBound (A : H →L[ℂ] H) : Prop :=
  ∃ B : H →L[ℂ] H, Function.LeftInverse B A ∧ Function.RightInverse B A ∧ ‖B‖ ≤ 4

theorem inverse_of_lower (h : ∀ x, ‖x‖ ≤ 4 * ‖ultrafilterOperator U p x‖) :
    InverseBound (ultrafilterOperator U p) := by
  obtain ⟨hi,hs⟩ := onto_of_lower h
  let A := ultrafilterOperator U p
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  refine ⟨e.symm.toContinuousLinearMap,e.symm_apply_apply,e.apply_symm_apply,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have he : ‖e.symm x‖ ≤ 4 * ‖e (e.symm x)‖ := h (e.symm x)
  rw [e.apply_symm_apply] at he
  exact he

variable {S : Set ℕ} {V : H ≃ₗᵢ[ℂ] H}

theorem Equation14.lower (h : Equation14 U V S) (hp : p ∈ freeUltrafilters ZZ)
    (hs : atTime '' S ∈ p) (x : H) :
    ‖x‖ ≤ 4 * ‖ultrafilterOperator U p x‖ := by
  rw [h.identify (p := p) (le_inf hp (le_principal_iff.mpr hs)),LinearIsometryEquiv.norm_map]
  linarith [average_lower U x]

theorem Equation14.inverses {X : Type*} [MeasurableSpace X] {T : System ZZ X}
    {F : Lp ℂ 2 T.measure ≃ₗᵢ[ℂ] Lp ℂ 2 T.measure}
    (h : Equation14 T.koopmanRep F S) (hp : p ∈ freeUltrafilters ZZ) (hs : atTime '' S ∈ p) :
    InverseBound (ultrafilterOperator T.koopmanRep p) ∧
    InverseBound (ultrafilterOperator T.koopmanZeroRep p) := by
  refine ⟨inverse_of_lower (h.lower hp hs),inverse_of_lower ?_⟩
  have hsub : Intertwines T.koopmanZeroRep T.koopmanRep (meanZero T.measure).subtypeL :=
    fun _ _ => rfl
  intro f
  have hb := h.lower hp hs ((meanZero T.measure).subtypeL f)
  rw [← hsub.ultrafilter] at hb
  exact hb

end Witness
end
end

/-! ## Palomar.Challenge -/

/-!
# Multiple topological recurrence along generalized polynomials without measurable recurrence

Review interface. The target is one proposition with a single existential binder
for S, not four separate existence statements. It does not import Witness.Main,
the simultaneous selection, or the proofs of the four clauses.
-/
section
noncomputable section
namespace Witness.Submission
open Mixing Torus MeasureTheory Filter
open scoped Topology InnerProductSpace
universe u v w
variable {X : Type u} [MeasurableSpace X]

/-- The first three limits use the same positive-time filter.
Pullback by the involution and rigidity along the doubles are both required. -/
structure Strong (T : Dyn X) (J : X → X) (S : Set ℕ) : Prop where
  preserves : MeasurePreserving J T.measure T.measure
  twice : Function.Involutive J
  commutes : Function.Commute (T.act step) J
  limit : ∀ f, Tendsto (fun n : ℕ => (T.koopmanRep step ^ n) f) (via S)
    (𝓝 (pull preserves twice f))
  doubles : ∀ f, Tendsto (fun n : ℕ => (T.koopmanRep step ^ (2*n)) f) (via S) (𝓝 f)

/-- Equation (1.4). U is Koopman pullback by the positive generator,
and V is pullback by the actual commuting involution. -/
structure Limit14 (T : Dyn X) (J : X → X) (S : Set ℕ) : Prop where
  preserves : MeasurePreserving J T.measure T.measure
  twice : Function.Involutive J
  commutes : Function.Commute (T.act step) J
  coefficients : ∀ x y : Lp ℂ 2 T.measure,
    Tendsto (fun n : ℕ => ⟪x,(T.koopmanRep step ^ n) y⟫_ℂ) (via S)
      (𝓝 ⟪x,pull preserves twice ((5/8 : ℂ) • y +
        (3/16 : ℂ) • (T.koopmanRep step y + (T.koopmanRep step)⁻¹ y))⟫_ℂ)

/-- Clause (2a). No cofinal subsystem is substituted for the specified
base here. Its measure, generator and projection are the original ones. -/
def Odometer (C : Clock X) (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ (c : X → ZMod 2) (hc : Measurable c),
    let T := skew coin C.R hc
    RankTwo T C.R coin ∧
    (∀ x e, T.act step (x,e) = (C.R.act step x,e + c x)) ∧
    Kronecker T C.R Prod.fst ∧ Sheets (swap (X := X)) Prod.fst ∧
    Strong T swap S ∧ ∃ A, Avoids T S η A

/-- Clause (2b). The one-circle base used for the compact extension
is not confused with the two-circle maximal eigenfunction factor. -/
def TorusCase (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ (a b : C1) (g : C(C1,ℝ)) (θ : C1 → C1), Measurable θ ∧
    (∀ x, AnalyticAt ℝ (fun t => g (wrap t)) x) ∧
    let T := rotor a b g
    T.measure = area ∧
    (∀ p, T.act step p = (p.1+a,p.2+b+wrap (g p.1))) ∧
    AnalyticDiffeomorphism T ∧ Distal T ∧ AllOrbits T ∧ UniqueLaw T ∧
    RankTwo T (rotation m a) m ∧
    Kronecker T (rotation area (a,(2:ℕ) • b)) (quotient θ) ∧
    Sheets H (quotient θ) ∧ Strong T H S ∧
    ∃ A, IsCompact A ∧ Avoids T S η A

/-- Clause (2c), phrased for every complex scalar. -/
def Weak (X : Type u) [MeasurableSpace X] (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ T : Dyn (X × ZMod 2),
    (∀ f (z : ℂ), T.koopmanRep step f = z • f → ∃ c : ℂ, ∀ᵐ x ∂T.measure, f x = c) ∧
    Strong T swap S ∧ ∃ A, Avoids T S η A

/-- Maximal spectral types on the reduced space. The test includes
all strongly mixing representations, not only Koopman representations,
and also asks for the vector-measure version without separability. -/
def Spectra (T : Dyn X) : Prop :=
  (maximalSpectralType T.koopmanZeroRep).Nonempty ∧
  ∀ {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (W : Rep K), IsStronglyMixing W →
      (∀ μ ∈ maximalSpectralType T.koopmanZeroRep, ∀ ν ∈ maximalSpectralType W, μ ⟂ₘ ν) ∧
      (∀ x y, dualVectorSpectralMeasure T.koopmanZeroRep x ⟂ₘ dualVectorSpectralMeasure W y)

/-- Clause (2d) together with the displayed limit, on the same system. -/
def Mild (X : Type u) [MeasurableSpace X] (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ T : Dyn (X × ZMod 2),
    (∀ (f : Lp ℂ 2 T.measure) (a : ℕ → ℕ), Tendsto a atTop atTop →
      Tendsto (fun n => (T.koopmanRep step ^ a n) f) atTop (𝓝 f) →
      ∃ c : ℂ, ∀ᵐ x ∂T.measure, f x = c) ∧
    (∀ p ∈ freeUltrafilters ZZ, atTime '' S ∈ p →
      IsUGenerated T.koopmanRep {p} ∧ InverseBound (ultrafilterOperator T.koopmanRep p) ∧
      InverseBound (ultrafilterOperator T.koopmanZeroRep p)) ∧
    Spectra.{u,v} T ∧ Limit14 T swap S ∧ ∃ A, Avoids T S η A

/-- All quantifiers shared by (1), (2a-d), and (1.4). -/
def Conclusion (C : Clock X) (η : ℝ) (S : Set ℕ) : Prop :=
  0 ∉ S ∧ S.Infinite ∧
  (∃ r : ℕ → ℕ, StrictMono r ∧ (∀ i, r i ∈ S) ∧ Tendsto r atTop (via S)) ∧
  (∃ p ∈ freeUltrafilters ZZ, atTime '' S ∈ p) ∧
  ColorReturns S ∧ AllOpenReturns.{w} S ∧
  Odometer C S η ∧ TorusCase S η ∧ Weak X S η ∧ Mild.{u,v} X S η

/-- The prescribed odometer in arbitrary coordinate presentation. -/
def TheoremA : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] (C : Clock Y) (η : ℝ), 0 < η → η < 1/2 →
    ∃ S, Conclusion.{u,v,w} C η S

/-- Same statement for the canonical inverse limit with normalized Haar. -/
def InverseLimitTheoremA : Prop :=
  ∀ (D : Periods) (η : ℝ), 0 < η → η < 1/2 →
    ∃ S, Conclusion.{0,v,w} D.clock η S

end Witness.Submission
end
end

/-! ## Mixing.EventMixing -/

/-
Adapted from Sohail Farhangi's Mixing.EventMixing (Apache 2.0).
Only the event/Koopman equivalence is needed here. The import and
the final application to joinings have been omitted or narrowed.
-/




section

noncomputable section

namespace Mixing

open Filter MeasureTheory Set
open scoped Topology


variable {G X : Type*} [CommGroup G] [MeasurableSpace X]

/-- The L² equivalence class of the indicator of a measurable event. -/
def eventVector (S : System G X) {A : Set X} (hA : MeasurableSet A) :
    Lp ℂ 2 S.measure := indicatorConstLp 2 hA (measure_ne_top _ _) 1

/-- The mean of the indicator of an event is its probability. -/
theorem integral_eventVector (S : System G X) {A : Set X} (hA : MeasurableSet A) :
    ∫ x, eventVector S hA x ∂S.measure = (S.measure.real A : ℂ) := by
  exact (integral_congr_ae indicatorConstLp_coeFn).trans (by rw [integral_indicator hA]; simp)

theorem koopman_event_coeff (S : System G X) (g : G) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    inner ℂ (eventVector S hA) (S.koopmanRep g (eventVector S hB)) =
      (S.measure.real (A ∩ S.act g ⁻¹' B) : ℂ) := by
  change inner ℂ (eventVector S hA)
    (Lp.compMeasurePreserving (S.act g) (S.preserves g) (eventVector S hB)) = _
  rw [eventVector, eventVector, Lp.indicatorConstLp_compMeasurePreserving]
  exact L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _

/-- The event formulation in part (iii) of Theorem 1.3. `Measure.real` represents
the values of the probability measure as real numbers. -/
def System.IsUMixingEvents (S : System G X) (P : Set (Ultrafilter G)) : Prop :=
  ∀ p ∈ P, ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) (p : Filter G)
      (𝓝 (S.measure.real A * S.measure.real B))

/-- A bounded operator vanishes if all its matrix coefficients on event indicators vanish. -/
theorem zero_of_event_coefficients (S : System G X) (D : Lp ℂ 2 S.measure →L[ℂ] Lp ℂ 2 S.measure)
    (hD : ∀ A B : Set X, ∀ (hA : MeasurableSet A) (hB : MeasurableSet B),
      inner ℂ (eventVector S hA) (D (eventVector S hB)) = 0) : D = 0 := by
  have hind : ∀ (z : ℂ) (A : Set X) (hA : MeasurableSet A),
      (Lp.simpleFunc.indicatorConst (μ := S.measure) 2 hA (measure_ne_top _ _) z : Lp ℂ 2 S.measure) =
        z • eventVector S hA := by
    intro z A hA
    let e := Lp.simpleFunc.indicatorConst (μ := S.measure) 2 hA (measure_ne_top _ _) z
    have he := (Lp.simpleFunc.toSimpleFunc_eq_toFun e).symm.trans
      (Lp.simpleFunc.toSimpleFunc_indicatorConst hA (measure_ne_top _ _) z)
    apply Lp.ext
    filter_upwards [he, Lp.coeFn_smul z (eventVector S hA),
      indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top S.measure A) (c := (1 : ℂ))]
      with x hx hc heA
    rw [hx, hc]
    change _ = z * eventVector S hA x
    rw [show eventVector S hA x = _ from heA]
    classical
    by_cases h : x ∈ A <;> simp [h]
  have hleft : ∀ (f : Lp ℂ 2 S.measure) (B : Set X) (hB : MeasurableSet B),
      inner ℂ f (D (eventVector S hB)) = 0 := by
    intro f B hB
    refine Lp.induction (μ := S.measure) (p := 2) (by norm_num)
      (fun f ↦ inner ℂ f (D (eventVector S hB)) = 0) ?_ ?_ ?_ f
    · intro c A hA hmass
      rw [hind c A hA, inner_smul_left, hD A B hA hB, mul_zero]
    · intro x y hx₀ hy₀ _ hx hy
      change inner ℂ ((hx₀.add hy₀).toLp (x + y)) (D (eventVector S hB)) = 0
      rw [MemLp.toLp_add hx₀ hy₀, inner_add_left, hx, hy, add_zero]
    · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  apply ContinuousLinearMap.ext
  intro k
  apply ext_inner_left ℂ
  intro f
  rw [zero_apply, inner_zero_right]
  refine Lp.induction (μ := S.measure) (p := 2) (by norm_num)
    (fun k ↦ inner ℂ f (D k) = 0) ?_ ?_ ?_ k
  · intro c B hB hmass
    rw [hind c B hB, map_smul, inner_smul_right, hleft f B hB, mul_zero]
  · intro x y hx₀ hy₀ _ hx hy
    change inner ℂ f (D ((hx₀.add hy₀).toLp (x + y))) = 0
    rw [MemLp.toLp_add hx₀ hy₀, map_add, inner_add_right, hx, hy, add_zero]
  · exact isClosed_eq (continuous_const.inner D.continuous) continuous_const

/-- Equivalence of the event and Koopman formulations of Theorem 1.3(iii). -/
theorem System.isUMixing_iff_events (S : System G X) (P : Set (Ultrafilter G)) :
    S.IsUMixing P ↔ S.IsUMixingEvents P := by
  rw [S.isUMixing_iff_lp_correlations]
  constructor
  · intro h p hp A B hA hB
    have hlim := h p hp (eventVector S hA) (eventVector S hB)
    simp only [koopman_event_coeff, integral_eventVector, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul] at hlim
    simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hlim
  · intro h p hp f k
    let c := constantOne S.measure
    let Q := InnerProductSpace.rankOne ℂ c c
    let A := ultrafilterOperator S.koopmanRep p
    have hQ (f k : Lp ℂ 2 S.measure) :
        inner ℂ f (Q k) = star (∫ x, f x ∂S.measure) * ∫ x, k x ∂S.measure := by
      simp only [Q, InnerProductSpace.rankOne_apply, inner_smul_right]
      rw [mul_comm, ← inner_conj_symm]
      exact congrArg₂ (· * ·) (congrArg star (inner_constantOne_left _ f))
        (inner_constantOne_left _ k)
    have hzero : A - Q = 0 := by
      apply zero_of_event_coefficients S
      intro C D hC hD
      have hc := (Complex.continuous_ofReal.tendsto _).comp (h p hp C D hC hD)
      have hl := tendsto_ultrafilterOperator_coeff S.koopmanRep p (eventVector S hC) (eventVector S hD)
      simp only [koopman_event_coeff] at hl
      have he := tendsto_nhds_unique hl hc
      rw [sub_apply, inner_sub_right, hQ, integral_eventVector,
        integral_eventVector, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      exact sub_eq_zero.mpr he
    have hAQ : A = Q := sub_eq_zero.mp hzero
    have hl := tendsto_ultrafilterOperator_coeff S.koopmanRep p f k
    change Tendsto _ _ (𝓝 (inner ℂ f (A k))) at hl
    rwa [hAQ, hQ] at hl

end Mixing
end
end

/-! ## Witness.EventTest -/

/-! The spectral conclusion applied to an arbitrary system satisfying the
ordinary positive-time, measurable-event definition of strong mixing. -/
section
noncomputable section
namespace Witness
open Mixing MeasureTheory Filter Set
open scoped Topology

theorem two_ends {p : ZZ → Prop} (hf : ∀ᶠ n in atTop, p (atTime n))
    (hb : ∀ᶠ n in atTop, p (atTime n)⁻¹) : ∀ᶠ g in cofinite, p g := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp hf
  obtain ⟨b,hh⟩ := eventually_atTop.mp hb
  apply mem_cofinite.mpr
  refine (((finite_lt_nat a).image atTime).union
    ((finite_lt_nat b).image (fun n => (atTime n)⁻¹))).subset ?_
  intro g hg
  change ¬ p g at hg
  obtain ⟨z,rfl⟩ := (Multiplicative.ofAdd (α := ℤ)).surjective g
  cases z with
  | ofNat n => exact Or.inl ⟨n,lt_of_not_ge (fun h => hg (ha n h)),rfl⟩
  | negSucc n => exact Or.inr ⟨n+1,lt_of_not_ge (fun h => hg (hh (n+1) h)),rfl⟩

universe u v
variable {X : Type u} [MeasurableSpace X] {Y : Type v} [MeasurableSpace Y]
def MixingEvents (R : Dyn Y) : Prop :=
  ∀ A B : Set Y, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ => R.measure.real (A ∩ advance R n ⁻¹' B)) atTop
      (𝓝 (R.measure.real A * R.measure.real B))

theorem negative_time (R : Dyn Y) {A B : Set Y} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (g : ZZ) :
    R.measure.real (A ∩ R.act g⁻¹ ⁻¹' B) = R.measure.real (B ∩ R.act g ⁻¹' A) := by
  rw [← (R.preserves g).measureReal_preimage
    (ha.inter (hb.preimage (R.preserves g⁻¹).measurable)).nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_preimage,mem_inter_iff,undo,and_comm]

theorem MixingEvents.spectral {R : Dyn Y} (h : MixingEvents R) :
    IsStronglyMixing R.koopmanZeroRep := by
  apply (isStronglyMixing_iff_isUMixing_free _).mpr
  apply (R.isUMixing_iff_events _).mpr
  intro p hp A B ha hb
  suffices hs : Tendsto (fun g => R.measure.real (A ∩ R.act g ⁻¹' B)) cofinite
      (𝓝 (R.measure.real A * R.measure.real B)) from hs.mono_left hp
  intro s hs
  apply two_ends
  · exact h A B ha hb hs
  · rw [mul_comm] at hs
    filter_upwards [h B A hb ha hs] with n hn
    rw [negative_time R ha hb]
    exact hn

theorem Submission.Spectra.for_system {T : Dyn X} (h : Submission.Spectra.{u,v} T)
    {R : Dyn Y} (hr : MixingEvents R) :
    ∀ μ ∈ maximalSpectralType T.koopmanZeroRep,
      ∀ ν ∈ maximalSpectralType R.koopmanZeroRep, μ ⟂ₘ ν :=
  (h.2 R.koopmanZeroRep hr.spectral).1

/-- In particular both maximal types are inhabited for any countably
generated comparison system satisfying the usual mixing condition. -/
theorem Submission.Spectra.representatives {T : Dyn X} (h : Submission.Spectra.{u,v} T)
    [MeasurableSpace.CountablyGenerated Y] {R : Dyn Y} (hr : MixingEvents R) :
    ∃ μ ∈ maximalSpectralType T.koopmanZeroRep,
      ∃ ν ∈ maximalSpectralType R.koopmanZeroRep, μ ⟂ₘ ν := by
  have _ : IsProbabilityMeasure R.measure := R.probability
  have _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have _ : SecondCountableTopology (Lp ℂ 2 R.measure) := inferInstance
  have _ : SecondCountableTopology (meanZero R.measure) := inferInstance
  obtain ⟨μ,hμ⟩ := h.1
  obtain ⟨ν,hν⟩ := maximalSpectralType_nonempty R.koopmanZeroRep
  exact ⟨μ,hμ,ν,hν,h.for_system hr μ hμ ν hν⟩

end Witness
end
end

/-! ## Witness.Infinite -/

/-! Relate cardinal infinitude of the inverse limit to unboundedness
of the finite cyclic quotients, without assuming strict growth. -/
section
noncomputable section
namespace Witness.Periods
open Set Filter

variable (q : ℕ → ℕ) (hd : ∀ {i j}, i ≤ j → q i ∣ q j)

def compatible : Set ((i : ℕ) → ZMod (q i)) :=
  {x | ∀ i j (h : i ≤ j), ZMod.castHom (hd h) (ZMod (q i)) (x j) = x i}

theorem infinite_iff (hq : ∀ i, 0 < q i) :
    (compatible q hd).Infinite ↔ Tendsto q atTop atTop := by
  have hm : Monotone q := fun _ _ h => Nat.le_of_dvd (hq _) (hd h)
  have hz (i : ℕ) : NeZero (q i) := ⟨(hq i).ne'⟩
  constructor
  · intro hi
    apply hm.tendsto_atTop_atTop
    intro b
    by_contra! hb
    have hfin : (range q).Finite := (finite_lt_nat b).subset (by
      rintro _ ⟨i,rfl⟩
      exact hb i)
    have hg := (range_nonempty q).isGreatest_csSup hfin
    obtain ⟨j,hj⟩ := hg.1
    have hall (k : ℕ) : q k ≤ q j := hj.symm ▸ hg.2 (mem_range_self k)
    apply hi
    apply Set.Finite.of_injOn (f := fun x => (x j).val)
      (t := {i | i < q j}) (fun x _ => ZMod.val_lt _) _ (finite_lt_nat _)
    intro x hx y hy he
    have hxy := ZMod.val_injective _ he
    funext i
    rcases le_total i j with h|h
    · exact (hx i j h).symm.trans ((congrArg _ hxy).trans (hy i j h))
    · have hu := (hx j i h).trans (hxy.trans (hy j i h).symm)
      apply ZMod.val_injective _
      have heq := congrArg ZMod.val hu
      rw [ZMod.castHom_apply,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.cast_eq_val,
        ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ((x i).val_lt.trans_le (hall i)),
        Nat.mod_eq_of_lt ((y i).val_lt.trans_le (hall i))] at heq
      exact heq
  · intro ht
    let f : ℕ → ((i : ℕ) → ZMod (q i)) := fun n _ => n
    have hi : Function.Injective f := by
      intro i j h
      obtain ⟨k,hk⟩ := (ht.eventually (eventually_gt_atTop (max i j))).exists
      have e := congrArg ZMod.val (congrFun h k)
      exact (ZMod.val_natCast_of_lt ((le_max_left i j).trans_lt hk)).symm.trans
        (e.trans (ZMod.val_natCast_of_lt ((le_max_right i j).trans_lt hk)))
    apply (infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩ i j h
    exact map_natCast _ n

end Witness.Periods
end
end

/-! ## Witness.UniqueRotation -/

/-! Dense rotations have only one invariant probability measure. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {G : Type*} [NormedAddCommGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {a : G} {ν : Measure G} [IsProbabilityMeasure ν]

theorem all_translations (hd : DenseRange fun n : ℕ => n • a)
    (h : MeasurePreserving (fun x => a+x) ν ν) : ν.IsAddLeftInvariant := by
  constructor
  intro u
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (φ := fun x => u+x) (measurable_const.add measurable_id).aemeasurable
    f.continuous.aestronglyMeasurable]
  have hc : Continuous (fun y : G => ∫ x, f (y+x) ∂ν) := by
    refine continuous_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ (integrable_const _) ?_
    · exact fun y => (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    · exact fun y => .of_forall fun x => f.norm_coe_le_norm _
    · exact .of_forall fun x => f.continuous.comp (continuous_id.add continuous_const)
  refine hd.induction_on (p := fun y => (∫ x, f (y+x) ∂ν) = ∫ x, f x ∂ν) u
    (isClosed_eq hc continuous_const) ?_
  intro n
  have hh := h.iterate n
  rw [add_left_iterate] at hh
  exact MeasurePreserving.integral_comp' (f := plus (n • a)) hh f

theorem unique_rotation (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (hd : DenseRange fun n : ℕ => n • a) : UniqueLaw (rotation μ a) := by
  intro ν hν hf
  have hv : MeasurePreserving (fun x => a+x) ν ν := by
    rwa [show (fun x => a+x) = (rotation μ a).act step from funext fun x => (rotate μ a x).symm]
  have hv' := all_translations hd hv
  have h1 := Measure.addHaarMeasure_unique ν (⊤ : TopologicalSpace.PositiveCompacts G)
  have h2 := Measure.addHaarMeasure_unique μ (⊤ : TopologicalSpace.PositiveCompacts G)
  change ν = μ
  simp only [TopologicalSpace.PositiveCompacts.coe_top,measure_univ,one_smul] at h1 h2
  exact h1.trans h2.symm
end Witness.Torus
end
end

/-! ## Witness.Perturb -/

/-! Multiplication by a large integer hits an arbitrary target exactly
after a small perturbation of the two angles. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

theorem adjust (x y : C1) {q : ℕ} (hq : 0 < q) :
    ∃ u : C1, q • u = y ∧ dist u x ≤ 1/(q:ℝ) := by
  let a := rep (y - q • x)
  refine ⟨x + wrap (a/q),?_,?_⟩
  · rw [smul_add,← wrap_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne')]
    rw [show wrap a = y - q • x from rep_wrap _]
    abel
  · rw [dist_eq_norm,add_sub_cancel_left]
    apply (wrap_le _).trans
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    unfold a
    rw [rep_norm]
    exact (half_bound _).trans (by norm_num)

theorem grid_hits (P : ℕ → ℕ) (hp : Tendsto P atTop atTop)
    (y : Square) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (k : ℕ) :
    ∀ᶠ x in residual Square, ∃ i ≥ k, dist (P i • x) y < r i := by
  apply residual_of_dense_open
  · refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x ⟨i,hi,hx⟩
    refine ⟨(fun z : Square => P i • z) ⁻¹' ball y (r i),?_,isOpen_ball.preimage
      (continuous_const_smul _),hx⟩
    exact fun z hz => ⟨i,hi,hz⟩
  · apply Metric.dense_iff.mpr
    intro x δ hd
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
    obtain ⟨i,hi,hu⟩ := ((eventually_ge_atTop k).and
      (hp.eventually (eventually_ge_atTop (n+1)))).exists
    have hq : 0 < P i := by omega
    have hlt : 1/(P i : ℝ) < δ := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu)) hn
    obtain ⟨a,ha,ha'⟩ := adjust x.1 y.1 hq
    obtain ⟨b,hb,hb'⟩ := adjust x.2 y.2 hq
    refine ⟨(a,b),?_,i,hi,?_⟩
    · rw [mem_ball,Prod.dist_eq]
      exact (max_le ha' hb').trans_lt hlt
    · rw [show P i • (a,b) = y from Prod.ext ha hb,dist_self]
      exact hr _
end Witness.Torus
end
end

/-! ## Witness.Angles -/

/-! One pair of angles meets all demands for coboundaries and all
tail-box demands for the prescribed chain of odometer periods. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def HitsBoxes (P : ℕ → ℕ) (a b : C1) : Prop :=
  ∀ (k : ℕ) (x y : C1) (r : ℝ), 0 < r → ∃ i ≥ k, dist (P i • a) x < r ∧ dist (P i • b) y < r

theorem angles (P : ℕ → ℕ) (hp : Tendsto P atTop atTop)
    (r : ℕ → ℕ → ℕ → ℝ) (hr : ∀ j b q, 0 < r j b q) :
    ∃ a b, HitsBoxes P a b ∧ ∀ (j b k : ℕ), ∃ q ≥ k, ‖q • a‖ < r j b q := by
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq Square
  have ht : ∀ᶠ w in residual Square, ∀ (j n k : ℕ), ∃ i ≥ k,
      dist (P i • w) (u j) < 1/((n : ℝ)+1) := by
    refine eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun n =>
      eventually_countable_forall.mpr fun k => ?_
    exact grid_hits P hp (u j) _ (fun _ => by positivity) k
  have hs : ∀ᶠ w in residual Square, ∀ (j b k : ℕ), ∃ q ≥ k, dist (q • w) 0 < r j b q := by
    refine eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun b =>
      eventually_countable_forall.mpr fun k => ?_
    exact grid_hits id tendsto_id 0 (r j b) (hr j b) k
  obtain ⟨w,h,h'⟩ := (dense_of_mem_residual (ht.and hs)).nonempty
  refine ⟨w.1,w.2,?_,?_⟩
  · intro k x y δ hd
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hu (x,y) _ (half_pos hd)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hd)
    obtain ⟨i,hi,he⟩ := h j n k
    have hl := dist_triangle (P i • w) (u j) (x,y)
    rw [dist_comm (x,y)] at hj
    have hlt : dist (P i • w) (x,y) < δ := by linarith
    rw [Prod.dist_eq,max_lt_iff] at hlt
    exact ⟨i,hi,hlt⟩
  · intro j b k
    obtain ⟨q,hq,he⟩ := h' j b k
    rw [Prod.dist_eq,max_lt_iff] at he
    exact ⟨q,hq,by simpa only [Prod.smul_fst,Prod.fst_zero,dist_zero_right] using he.1⟩
end Witness.Torus
end
end

/-! ## Witness.Subarcs -/

/-! Closed subarcs encoding a finite binary word. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def tick (L : ℕ) := wrap (1/(L:ℝ))

theorem tick_le (L : ℕ) : ‖tick L‖ ≤ 1/(L:ℝ) :=
  (wrap_le _).trans (le_of_eq (abs_of_nonneg (by positivity)))

theorem tick_lower {L i : ℕ} (hi : 0 < i) (hu : i < L) : 1/(L:ℝ) ≤ ‖i • tick L‖ := by
  rw [tick,← wrap_mul,mul_one_div]
  have e := AddCircle.norm_div_natCast (p := (1:ℝ)) (m := i) (n := L)
  rw [mul_one,one_mul,Nat.mod_eq_of_lt hu] at e
  refine le_trans ?_ e.ge
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show 1 ≤ min i (L-i) by omega)

theorem separated {L i j : ℕ} (hi : i < L) (hj : j < L) (h : i ≠ j) :
    1/(L:ℝ) ≤ dist (i • tick L) (j • tick L) := by
  have sub {m n : ℕ} (he : n ≤ m) :
      (m-n) • tick L = m • tick L - n • tick L := by
    rw [eq_sub_iff_add_eq,← add_smul,Nat.sub_add_cancel he]
  rcases lt_or_gt_of_ne h with h|h
  · rw [dist_comm,dist_eq_norm,← sub h.le]
    exact tick_lower (by omega) (by omega)
  · rw [dist_eq_norm,← sub h.le]
    exact tick_lower (by omega) (by omega)

def arc (L : ℕ) (e : ℝ) (i : ℕ) :=
  closedBall (i • tick L) ((1-e)/L/2)

theorem on_arc {L i : ℕ} {e : ℝ} {x : C1} (h : x ∈ arc L e i) (d : ℕ) :
    x + d • tick L ∈ arc L e (i+d) := by
  unfold arc
  rwa [mem_closedBall,add_smul,dist_add_right]
  
theorem arcs_disjoint {L i j : ℕ} (hi : i < L) (hj : j < L) (h : i ≠ j)
    {e : ℝ} (he : 0 < e) : Disjoint (arc L e i) (arc L e j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rw [arc,mem_closedBall,dist_comm] at hx
  rw [arc,mem_closedBall] at hy
  have h0 : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh := (separated hi hj h).trans (dist_triangle _ x _)
  have hlt : (1-e)/L < 1/(L:ℝ) := div_lt_div_of_pos_right (by linarith) h0
  linarith

theorem arc_mass {L : ℕ} (hL : 0 < L) {e : ℝ} (he : 0 < e) (hu : e ≤ 1)
    (i : ℕ) : m.real (arc L e i) = (1-e)/L := by
  have h : (1-e)/L ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (L:ℝ)),one_mul]
    linarith [show (1:ℝ) ≤ L by exact_mod_cast (show 1 ≤ L from hL)]
  rw [arc,measureReal_def,AddCircle.volume_closedBall,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    min_eq_right h,ENNReal.toReal_ofReal (by exact div_nonneg (by linarith) (by positivity))]
end Witness.Torus
end
end

/-! ## Witness.Code -/

/-! Encoding one binary tile; no divisibility constraint on its length. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : Tile} {e : ℝ}

def safe (T : Tile) (e : ℝ) := ⋃ i ∈ T.good, arc T.len e i

theorem safe_closed (T : Tile) (e : ℝ) : IsClosed (safe T e) :=
  T.good.finite_toSet.isClosed_biUnion (fun _ _ => isClosed_closedBall)

theorem safe_mass (ha : Accurate T e) (he : 0 < e) (hu : e < 1) :
    1-2*e < m.real (safe T e) := by
  have hL := T.bound
  have hp : (0:ℝ) < T.len := Nat.cast_pos.mpr (by omega)
  have ht := mul_lt_mul_of_pos_right ha (sub_pos.mpr hu)
  have hd : ∀ i ∈ T.good, m.real (arc T.len e i) = (1-e)/T.len :=
    fun i _ => arc_mass (by omega) he hu.le i
  rw [safe,measureReal_biUnion_finset,Finset.sum_congr rfl hd,Finset.sum_const,nsmul_eq_mul,
      ← mul_div_assoc,lt_div_iff₀ hp]
  · nlinarith [mul_nonneg (sq_nonneg e) hp.le]
  · intro i hi j hj hne
    exact arcs_disjoint (Finset.mem_range.mp (T.inside hi)) (Finset.mem_range.mp (T.inside hj))
      hne he
  · exact fun _ _ => isClosed_closedBall.measurableSet

def digitArcs (T : Tile) (e : ℝ) (a : ZMod 2) :=
  ⋃ i ∈ ((Finset.range T.len).filter fun i => T.bit i = a), arc T.len e i

theorem digits_closed (T : Tile) (e : ℝ) (a : ZMod 2) : IsClosed (digitArcs T e a) :=
  ((Finset.range T.len).filter fun i => T.bit i = a).finite_toSet.isClosed_biUnion
    (fun _ _ => isClosed_closedBall)

def bitHeight (i : ZMod 2) : ℝ := if i = 0 then 0 else 1/2

theorem interpolate (T : Tile) (he : 0 < e) :
    ∃ g : C(C1,ℝ), ∀ i < T.len, ∀ x ∈ arc T.len e i, g x = bitHeight (T.bit i) := by
  have hd : Disjoint (digitArcs T e 0) (digitArcs T e 1) := by
    apply Set.disjoint_left.mpr
    simp only [digitArcs,mem_iUnion,Finset.mem_filter,Finset.mem_range]
    rintro x ⟨i,⟨hi,h₀⟩,hx⟩ ⟨j,⟨hj,h₁⟩,hy⟩
    apply Set.disjoint_left.mp (arcs_disjoint hi hj _ he) hx hy
    rintro rfl
    simp [h₀] at h₁
  obtain ⟨f,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed
    (digits_closed T e 0) (digits_closed T e 1) hd
  refine ⟨⟨fun x => f x / 2,by fun_prop⟩,?_⟩
  intro i hi x hx
  change f x / 2 = _
  have hm : x ∈ digitArcs T e (T.bit i) :=
    mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,rfl⟩,hx⟩
  rcases (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide) (T.bit i) with h|h
  · rw [h] at hm ⊢
    simp [h0 hm, bitHeight]
  · rw [h] at hm ⊢
    simp [h1 hm, bitHeight]
end Witness.Torus
end
end

/-! ## Witness.Wave -/

/-! Uniform approximation with a chosen entire extension, obtained by
linear induction on the Fourier span. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

structure Wave where
  p : C(C1,ℝ)
  ext : ℂ → ℂ
  diff : Differentiable ℂ ext
  agrees : ∀ t : ℝ, (ext t).re = p (wrap t)

theorem extend_span {f : C(C1,ℂ)} (hf : f ∈ Submodule.span ℂ (range (@fourier 1))) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ ∀ t : ℝ, P t = f (wrap t) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    refine ⟨fun z => Complex.exp (2 * ↑Real.pi * Complex.I * (i:ℂ) * z / ((1:ℝ):ℂ)),
      by fun_prop,fun t => ?_⟩
    exact fourier_coe_apply.symm
  | zero => exact ⟨fun _ => 0,differentiable_const _,fun _ => rfl⟩
  | add f g _ _ ih ig =>
    obtain ⟨P,hP,h⟩ := ih
    obtain ⟨Q,hQ,k⟩ := ig
    refine ⟨P+Q,hP.add hQ,fun t => ?_⟩
    rw [Pi.add_apply,h,k]; rfl
  | smul c f _ ih =>
    obtain ⟨P,hP,h⟩ := ih
    refine ⟨c • P,hP.const_smul c,fun t => ?_⟩
    rw [Pi.smul_apply,h]; rfl

theorem approximate_wave (g : C(C1,ℝ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ w : Wave, ∀ x, |w.p x - g x| < δ := by
  let u : C(C1,ℂ) := ⟨fun x => g x,by fun_prop⟩
  have hu : u ∈ (Submodule.span ℂ (range (@fourier 1))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨f,hf,he⟩ := Metric.mem_closure_iff.mp
    (show u ∈ closure (↑(Submodule.span ℂ (range (@fourier 1))) : Set C(C1,ℂ)) from hu) δ hd
  obtain ⟨P,hP,h⟩ := extend_span hf
  refine ⟨⟨⟨fun t => (f t).re,by fun_prop⟩,P,hP,fun t => by rw [h]; rfl⟩,?_⟩
  intro x
  rw [dist_comm] at he
  have hx := (ContinuousMap.dist_apply_le_dist x).trans_lt he
  rw [dist_eq_norm] at hx
  exact (Complex.abs_re_le_norm _).trans_lt hx
end Witness.Torus
end
end

/-! ## Witness.Encode -/

/-! A large common set for all shifts in one tile, also controlling
the doubled transfer modulo one. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

theorem digit_half (b : ZMod 2) : wrap (bitHeight (b+1) - bitHeight b) = half := by
  rw [map_sub]
  rcases (show ∀ j : ZMod 2, j = 0 ∨ j = 1 by decide) b with rfl|rfl
  · simp [bitHeight,half]
  · have ht : -half = half := neg_eq_iff_add_eq_zero.mpr half_twice
    rw [show (1 : ZMod 2)+1 = 0 by decide]
    simpa [bitHeight,half] using ht

theorem digit_double (b : ZMod 2) : 2 • wrap (bitHeight b) = 0 := by
  rw [two_smul]
  by_cases h : b = 0
  · simp [bitHeight,h]
  · simpa [bitHeight,h,half] using half_twice

structure Encoded (T : Tile) (e δ : ℝ) where
  w : Wave
  radius : ℝ
  pos : 0 < radius
  doubles : ∀ x ∈ safe T e, ‖(2:ℕ) • wrap (w.p x)‖ < 2*δ
  shifts : ∀ x ∈ safe T e, ∀ d ∈ T.moves, ∀ u : C1, dist u (d • tick T.len) < radius →
    ‖wrap (w.p (x+u) - w.p x) - half‖ < 3*δ

theorem encode (T : Tile) {e δ : ℝ} (he : 0 < e) (hd : 0 < δ) :
    Nonempty (Encoded T e δ) := by
  obtain ⟨g,hg⟩ := interpolate T he
  obtain ⟨w,hw⟩ := approximate_wave g hd
  obtain ⟨r,hr,ht⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous w.p.continuous) δ hd
  refine ⟨⟨w,r,hr,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    have hc := hg i (Finset.mem_range.mp (T.inside hi)) x hx
    have h0 : (2 : ℕ) • wrap (g x) = 0 := by rw [hc,digit_double]
    rw [← sub_zero ((2:ℕ) • _),← h0,← smul_sub,← map_sub]
    apply norm_nsmul_le.trans_lt
    rw [Nat.cast_ofNat]
    exact mul_lt_mul_of_pos_left ((wrap_le _).trans_lt (hw x)) (by norm_num)
  · intro x hx d hh u hu
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    let y := x + d • tick T.len
    have hc : wrap (g y - g x) = half := by
      obtain ⟨h₁,h₂⟩ := T.flip _ hi _ hh
      rw [hg _ h₁ y (on_arc hx d),hg i (Finset.mem_range.mp (T.inside hi)) x hx,h₂,digit_half]
    have hb : |w.p (x+u) - w.p y| < δ := by
      rw [← Real.dist_eq]
      exact ht (by rwa [show y = x + d • tick T.len from rfl,dist_add_left])
    rw [← hc,← map_sub]
    apply (wrap_le _).trans_lt
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp (hw y)).1,(abs_lt.mp (hw y)).2,
        (abs_lt.mp (hw x)).1,(abs_lt.mp (hw x)).2,(abs_lt.mp hb).1,(abs_lt.mp hb).2]
end Witness.Torus
end
end

/-! ## Witness.Cob -/

/-! A small resonant difference, with arbitrary prescribed precision
on an arbitrary fixed complex disk. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

namespace Wave
variable (w : Wave)

def atom (q : ℕ) : C(C1,ℝ) :=
  ⟨fun x => w.p (q • x),by fun_prop⟩

def cob (q : ℕ) (a : C1) (z : ℂ) : ℂ :=
  w.ext ((q:ℂ)*z + (rep (q • a):ℂ)) - w.ext ((q:ℂ)*z)

theorem cob_diff (q : ℕ) (a : C1) : Differentiable ℂ (w.cob q a) := by
  unfold cob
  have h := w.diff
  fun_prop

theorem cob_real (q : ℕ) (a : C1) (t : ℝ) :
    (w.cob q a t).re = w.atom q (wrap t + a) - w.atom q (wrap t) := by
  rw [cob,Complex.sub_re,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_add,w.agrees,w.agrees,map_add,wrap_mul,rep_wrap]
  change _ = w.p (q • (wrap t + a)) - w.p (q • wrap t)
  rw [smul_add]

theorem precision (q : ℕ) (R : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : C1, ‖q • a‖ < r → ∀ z : ℂ, ‖z‖ ≤ R → ‖w.cob q a z‖ < δ := by
  let F : ℂ × ℝ → ℂ := fun u => w.ext ((q:ℂ)*u.1 + u.2)
  have hc : Continuous F := w.diff.continuous.comp (by fun_prop :
    Continuous fun u : ℂ × ℝ => (q:ℂ)*u.1 + (u.2:ℂ))
  let K := closedBall (0:ℂ) R ×ˢ closedBall (0:ℝ) 1
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨r,hr,he⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc.continuousOn) δ hd
  refine ⟨r,hr,?_⟩
  intro a ha z hz
  have h : z ∈ closedBall (0:ℂ) R := by rwa [mem_closedBall,dist_zero_right]
  have h1 : (z,rep (q • a)) ∈ K := by
    refine ⟨h,?_⟩
    change rep _ ∈ closedBall (0:ℝ) 1
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,rep_norm]
    exact (half_bound _).trans (by norm_num)
  have h2 : (z,0) ∈ K := ⟨h,mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1)⟩
  have h3 : dist (z,rep (q • a)) (z,(0:ℝ)) < r := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨by simpa,by simpa [Real.norm_eq_abs,rep_norm]⟩
  have hb := he _ h1 _ h2 h3
  simpa only [F,cob,Complex.ofReal_zero,add_zero,dist_eq_norm] using hb
end Wave
end Witness.Torus
end
end

/-! ## Witness.Control -/

/-! Uniform estimates for every selected direction of a word. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

theorem scaled_dist (n : ℕ) (x y : C1) :
    dist (n • x) (n • y) ≤ n * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← smul_sub]
  exact norm_nsmul_le

theorem scaled_small {u v : C1} {L d : ℕ} (hd : d < L) {δ : ℝ}
    (hu : dist u v < δ/L) : dist (d • u) (d • v) < δ := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  apply (scaled_dist _ _ _).trans_lt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd.le) dist_nonneg)
  exact (lt_div_iff₀' hL).mp hu

structure Control (T : Tile) (a b : C1) (q p : ℕ) (F : C(C1,ℝ)) (δ r : ℝ) : Prop where
  horizontal : ∀ d < T.len, ‖(p*d) • a‖ < δ
  vertical : ∀ d < T.len, ‖(p*d) • b‖ < δ
  transport : ∀ d < T.len, dist (q • ((p*d) • a)) (d • tick T.len) < r
  previous : ∀ d < T.len, ∀ x, |F (x+(p*d) • a) - F x| < δ

theorem control {P : ℕ → ℕ} {a b : C1} (hp : HitsBoxes P a b)
    (T : Tile) (F : C(C1,ℝ)) {δ r : ℝ} (hd : 0 < δ) (hr : 0 < r) :
    ∀ᶠ q : ℕ in atTop, ∀ k : ℕ, ∃ i ≥ k, Control T a b q (P i) F δ r := by
  obtain ⟨s,hs,hF⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) δ hd
  let l := (T.len:ℝ)
  let h := min δ s / l / 2
  have hl : 0 < l := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) T.bound)
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hh
  filter_upwards [eventually_ge_atTop (n+1)] with q hq
  have hqp : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  obtain ⟨v,hv,hv'⟩ := adjust 0 (tick T.len) (q := q) (by omega)
  have hlt : dist v 0 < h :=
    hv'.trans_lt ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq)).trans_lt hn)
  intro k
  obtain ⟨i,hi,h1,h2⟩ := hp k v 0 (min h (r/l/q)) (by positivity)
  have h3 : dist (P i • a) 0 < min δ s / l :=
    (dist_triangle _ v _).trans_lt
      ((add_lt_add (lt_min_iff.mp h1).1 hlt).trans_eq (add_halves _))
  have h4 (d) (hd : d < T.len) : ‖(P i*d) • a‖ < min δ s := by
    have hu := scaled_small hd (δ := min δ s) h3
    rwa [smul_zero,dist_zero_right,← mul_smul,mul_comm d] at hu
  refine ⟨i,hi,fun d hd => (lt_min_iff.mp (h4 d hd)).1,?_,?_,?_⟩
  · intro d hd
    have hb : dist (P i • b) 0 < min δ s / l :=
      (lt_min_iff.mp h2).1.trans (half_lt_self (by positivity))
    have hu := scaled_small hd (δ := min δ s) hb
    rw [smul_zero,dist_zero_right,← mul_smul,mul_comm d] at hu
    exact (lt_min_iff.mp hu).1
  · intro d hd
    rw [mul_comm (P i),mul_smul,smul_comm q d,← hv]
    apply scaled_small hd
    exact (scaled_dist _ _ _).trans_lt ((lt_div_iff₀' hqp).mp (lt_min_iff.mp h1).2)
  · intro d hd x
    rw [← Real.dist_eq]
    exact hF (by rw [dist_self_add_left]; exact (lt_min_iff.mp (h4 d hd)).2)
end Witness.Torus
end
end

/-! ## Witness.Resonance -/

/-! At each step any previous finite set of protected times may be
specified, and both the next odometer index and the frequency may
be required to exceed any lower bound. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : ℕ → Tile} {e : ℕ → ℝ}

abbrev Words (T : ℕ → Tile) (e : ℕ → ℝ) := ∀ j, Encoded (T j) (e j) (e j)

def Small (w : Wave) (q : ℕ) (a : C1) (j M : ℕ) (δ : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ (j:ℝ)+1 → ‖w.cob q a z‖ < δ/((M:ℝ)+1)

structure Resonant (P : ℕ → ℕ) (W : Words T e) (a b : C1) : Prop where
  dense : HitsBoxes P a b
  frequent : ∀ (j M k : ℕ), ∃ q ≥ k, Small (W j).w q a j M (e j)

theorem resonate {P : ℕ → ℕ} (hp : Tendsto P atTop atTop) (W : Words T e)
    (he : ∀ j, 0 < e j) : ∃ a b, Resonant P W a b := by
  choose r hr h using fun j M q : ℕ =>
    (W j).w.precision q ((j:ℝ)+1) (div_pos (he j) (show 0 < (M:ℝ)+1 by positivity))
  obtain ⟨a,b,hd,hg⟩ := angles P hp r hr
  refine ⟨a,b,hd,fun j M k => ?_⟩
  obtain ⟨q,hq,hq'⟩ := hg j M k
  exact ⟨q,hq,h j M q a hq'⟩

variable {P : ℕ → ℕ} {W : Words T e} {a b : C1}

structure Need where
  k : ℕ
  threshold : ℕ
  M : ℕ
  F : C(C1,ℝ)

theorem Resonant.next (h : Resonant P W a b) (hp : Tendsto P atTop atTop)
    (he : ∀ j, 0 < e j) (j : ℕ) (s : Need) :
    ∃ q i : ℕ, 0 < q ∧ Small (W j).w q a j s.M (e j) ∧
      s.k ≤ i ∧ s.threshold ≤ P i ∧ Control (T j) a b q (P i) s.F (e j) (W j).radius := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (control h.dense (T j) s.F (he j) (W j).pos)
  obtain ⟨q,hq,hs⟩ := h.frequent j s.M (n+1)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hp.eventually (eventually_ge_atTop s.threshold))
  obtain ⟨i,hi,hu⟩ := hn q (by omega) (max k s.k)
  exact ⟨q,i,by omega,hs,by omega,hk _ (by omega),hu⟩
end Witness.Torus
end
end

/-! ## Witness.Schedule -/

/-! Recursive selection of the periods. No estimates for the
non-analytic witnesses are used here except through growth requests. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : ℕ → Tile} {e : ℕ → ℝ}

def prefixWave (W : Words T e) (q : ℕ → ℕ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, (W i).w.atom (q i)

structure Score (W : Words T e) (P : ℕ → ℕ) (a b : C1) where
  q : ℕ → ℕ
  M : ℕ → ℕ
  positive : ∀ j, 0 < q j
  small : ∀ j, Small (W j).w (q j) a j (M j) (e j)
  protects : ∀ i j, i < j → P i * (T i).len ≤ M j
  move : ∀ j, Control (T j) a b (q j) (P j) (prefixWave W q j) (e j) (W j).radius

theorem schedule {W : Words T e} {P : ℕ → ℕ} {a b : C1}
    (h : Resonant P W a b) (hp : Tendsto P atTop atTop) (he : ∀ j, 0 < e j)
    (init : ℕ) (demand : ℕ → ℕ → ℕ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ init ≤ P (u 0) ∧
      (∀ j, demand j (P (u j)) * P (u j) ≤ P (u (j+1))) ∧
      Nonempty (Score W (P ∘ u) a b) := by
  choose q i hq hs hk ht hc using h.next hp he
  let next : ℕ → Need → Need := fun j s =>
    ⟨i j s + 1, demand j (P (i j s)) * P (i j s), max s.M (P (i j s) * (T j).len),
      s.F + (W j).w.atom (q j s)⟩
  let s : ℕ → Need := Nat.rec ⟨0,init,0,0⟩ next
  let u := fun j => i j (s j)
  let f := fun j => q j (s j)
  have hM : Monotone (fun j => (s j).M) :=
    monotone_nat_of_le_succ fun j => le_max_left _ _
  have hF (j) : (s j).F = prefixWave W f j := by
    induction j with
    | zero =>
      rw [prefixWave,Finset.range_zero,Finset.sum_empty]
      rfl
    | succ j ih =>
      rw [prefixWave,Finset.sum_range_succ]
      exact congrArg (· + (W j).w.atom (f j)) ih
  have hu : StrictMono u :=
    strictMono_nat_of_lt_succ fun j => hk (j+1) (s (j+1))
  refine ⟨u,hu,ht 0 (s 0),fun j => ht (j+1) (s (j+1)),⟨⟨f,fun j => (s j).M,
    fun j => hq j (s j),fun j => hs j (s j),?_,?_⟩⟩⟩
  · intro l j hlj
    exact le_trans (show P (u l) * (T l).len ≤ (s (l+1)).M from le_max_right _ _) (hM hlj)
  · intro j
    rw [← hF j]
    exact hc j (s j)
end Witness.Torus
end
end

/-! ## Witness.Entire -/

/-! The skew function is the real part of an entire function on
the real axis. Uniform bounds are required only eventually on each
fixed disk. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

theorem summable_majorant (D : ℕ → ℂ → ℂ) (hd : ∀ j, Differentiable ℂ (D j))
    {e : ℕ → ℝ} (he : Summable e) (hb : ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ (j:ℝ)+1 → ‖D j z‖ ≤ e j)
    (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ i z, ‖z‖ ≤ R → ‖D i z‖ ≤ u i := by
  choose b hb' using fun j => (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    (hd j).continuous.continuousOn
  refine ⟨fun j => if R ≤ (j:ℝ)+1 then e j else b j,he.congr_atTop ?_,?_⟩
  · obtain ⟨n,hn⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop n] with j hj
    rw [ite_eq_left (show R ≤ (j:ℝ)+1 by linarith [Nat.cast_le (α := ℝ) |>.mpr hj])]
  · intro i z hz
    dsimp only
    split
    · exact hb _ _ (hz.trans ‹_›)
    · exact hb' i z (by rwa [mem_closedBall,dist_zero_right])

theorem entire_series (D : ℕ → ℂ → ℂ) (hd : ∀ j, Differentiable ℂ (D j))
    {e : ℕ → ℝ} (he : Summable e) (hb : ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ (j:ℝ)+1 → ‖D j z‖ ≤ e j) :
    Differentiable ℂ (fun z => ∑' j, D j z) ∧ ∀ z : ℂ, Summable (fun i => D i z) := by
  constructor
  · intro z
    obtain ⟨u,hu,hu'⟩ := summable_majorant D hd he hb (‖z‖+1)
    have hh := Complex.differentiableOn_tsum_of_summable_norm hu
      (fun j => (hd j).differentiableOn) (isOpen_ball (x := (0:ℂ)) (ε := ‖z‖+1))
      (fun j x hx => hu' j x (by rw [mem_ball,dist_zero_right] at hx; exact hx.le))
    exact hh.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball,dist_zero_right]; linarith))
  · intro z
    obtain ⟨u,hu,hu'⟩ := summable_majorant D hd he hb ‖z‖
    exact Summable.of_norm_bounded hu fun i => hu' _ _ le_rfl

theorem real_analytic {D : ℂ → ℂ} (hD : Differentiable ℂ D) (t : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => (D x).re) t := by
  have ha : AnalyticAt ℝ D (t:ℂ) := (hD.analyticAt _).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (ha.comp (Complex.ofRealCLM.analyticAt t))
end Witness.Torus
end
end

/-! ## Witness.Series -/

/-! Descending the resonant series to the circle. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

def term (j : ℕ) (x : C1) : ℝ :=
  (W j).w.atom (D.q j) (x+a) - (W j).w.atom (D.q j) x

def complexTerm (j : ℕ) := (W j).w.cob (D.q j) a

def phi (x : C1) := ∑' j, D.term j x

theorem on_real (j : ℕ) (t : ℝ) : (D.complexTerm j t).re = D.term j (wrap t) :=
  (W j).w.cob_real _ _ _

theorem disk (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ (j:ℝ)+1) : ‖D.complexTerm j z‖ ≤ e j := by
  have h : ‖D.complexTerm j z‖ * ((D.M j:ℝ)+1) < e j :=
    (lt_div_iff₀ (by positivity)).mp (D.small j z hz)
  nlinarith [mul_nonneg (norm_nonneg (D.complexTerm j z))
    (Nat.cast_nonneg (α := ℝ) (D.M j))]

theorem term_bound (j : ℕ) (x : C1) : ‖D.term j x‖ ≤ e j := by
  have hz : ‖(rep x:ℂ)‖ ≤ (j:ℝ)+1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,rep_norm]
    linarith [half_bound x,Nat.cast_nonneg (α := ℝ) j]
  have hh := (Complex.abs_re_le_norm _).trans (D.disk j _ hz)
  rw [Real.norm_eq_abs,← rep_wrap x,← D.on_real]
  exact hh

theorem summable (he : Summable e) (x : C1) : Summable (fun j => D.term j x) :=
  Summable.of_norm_bounded he (fun i => D.term_bound i x)

theorem continuous (he : Summable e) : Continuous D.phi := by
  exact continuous_tsum (fun j => (show Continuous (D.term j) by unfold term; fun_prop)) he
    D.term_bound

theorem analytic (he : Summable e) (t : ℝ) :
    AnalyticAt ℝ (fun t => D.phi (wrap t)) t := by
  obtain ⟨hh,hs⟩ := entire_series D.complexTerm (fun j => (W j).w.cob_diff _ _) he D.disk
  apply (real_analytic hh t).congr
  exact .of_forall fun x => by
    dsimp only [phi]
    rw [Complex.re_tsum (hs (x:ℂ))]
    exact tsum_congr fun j => D.on_real j x
end Score
end Witness.Torus
end
end

/-! ## Witness.TailBound -/

/-! An explicit summable tail, uniform for the previously selected
times. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def remainder (e : ℕ → ℝ) (j : ℕ) := ∑' i, e (i+(j+1))

theorem rem_limit {e : ℕ → ℝ} (he : Summable e) :
    Tendsto (remainder e) atTop (𝓝 0) := by
  have h : remainder e = fun j => (∑' i, e i) - ∑ i ∈ Finset.range (j+1), e i := by
    funext j
    exact eq_sub_of_add_eq' (he.sum_add_tsum_nat_add _)
  rw [h]
  simpa using (tendsto_const_nhds (x := ∑' i, e i)).sub
    (he.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1))

theorem rem_le {e : ℕ → ℝ} (he : Summable e) (hp : ∀ i, 0 < e i) (j : ℕ) :
    remainder e j ≤ ∑' i, e i := by
  rw [← he.sum_add_tsum_nat_add (j+1)]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => (hp i).le)



variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

theorem protect (he : Summable e) {j n : ℕ} (hn : 0 < n) (ht : n ≤ P j * (T j).len)
    (x : C1) :
    |D.phi x - ∑ i ∈ Finset.range (j+1), D.term i x| ≤ remainder e j / n := by
  have hs := D.summable he x
  change |(∑' i, D.term i x) - _| ≤ _
  rw [← hs.sum_add_tsum_nat_add (j+1),add_sub_cancel_left,← Real.norm_eq_abs]
  have hu (i : ℕ) : ‖D.term (i+(j+1)) x‖ ≤ e (i+(j+1)) / n := by
    let k := i+(j+1)
    have hn' : (n:ℝ) ≤ D.M k :=
      Nat.cast_le.mpr (ht.trans (D.protects j k (by unfold k; omega)))
    have hz : ‖(rep x:ℂ)‖ ≤ (k:ℝ)+1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,rep_norm]
      linarith [half_bound x,Nat.cast_nonneg (α := ℝ) k]
    have hh := (Complex.abs_re_le_norm _).trans_lt (D.small k _ hz)
    change |(D.complexTerm k (rep x)).re| < _ at hh
    rw [D.on_real,rep_wrap] at hh
    change ‖D.term k x‖ ≤ e k / n
    rw [Real.norm_eq_abs,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ) ≤ D.M k + (1:ℝ)) (abs_nonneg _)).trans
      ((lt_div_iff₀ (by positivity)).mp hh).le
  have hv := ((summable_nat_add_iff (j+1)).mpr he).div_const (n:ℝ)
  refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff (j+1)).mpr hs).norm).trans ?_
  rw [remainder,← tsum_div_const]
  exact Summable.tsum_le_tsum hu ((summable_nat_add_iff (j+1)).mpr hs).norm hv
end Score
end Witness.Torus
end
end

/-! ## Witness.OrbitSum -/

/-! Orbit sums telescope on all finite initial segments. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def orbitSum (g : C1 → ℝ) (a : C1) (n : ℕ) (x : C1) :=
  ∑ i ∈ Finset.range n, g (x+i • a)

theorem orbit_telescope (f : C1 → ℝ) (a : C1) (n : ℕ) (x : C1) :
    orbitSum (fun y => f (y+a) - f y) a n x = f (x+n • a) - f x := by
  unfold orbitSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,add_smul,one_smul,← add_assoc]
    dsimp only
    abel

theorem orbit_error {n : ℕ} (hn : 0 < n) (g f : C1 → ℝ) (a x : C1) {δ : ℝ}
    (h : ∀ y, |g y - (f (y+a)-f y)| ≤ δ/n) :
    |orbitSum g a n x - (f (x+n • a) - f x)| ≤ δ := by
  rw [← orbit_telescope,orbitSum,orbitSum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun i _ => h (x+i • a))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]



variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

def F (j : ℕ) : C(C1,ℝ) := prefixWave W D.q j

theorem F_succ (j : ℕ) (x : C1) :
    D.F (j+1) x = D.F j x + (W j).w.atom (D.q j) x := by
  rw [F,prefixWave,Finset.sum_range_succ]
  rfl

theorem finite_diff (j : ℕ) (x : C1) :
    ∑ i ∈ Finset.range j, D.term i x = D.F j (x+a) - D.F j x := by
  induction j with
  | zero => simp [F,prefixWave]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,D.F_succ,D.F_succ]
    unfold term
    abel

theorem orbit_bound (he : Summable e) {j n : ℕ} (hn : 0 < n) (ht : n ≤ P j * (T j).len)
    (x : C1) :
    |orbitSum D.phi a n x - (D.F (j+1) (x+n • a) - D.F (j+1) x)| ≤ remainder e j := by
  apply orbit_error hn
  intro y
  rw [← D.finite_diff]
  exact D.protect he hn ht y
end Score
end Witness.Torus
end
end

/-! ## Witness.HalfTurn -/

/-! The vertical displacement is close to a half-turn on a *common*
compact horizontal set for all directions in a word. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

def E (j : ℕ) := (fun x : C1 => D.q j • x) ⁻¹' safe (T j) (e j)

theorem E_closed (j : ℕ) : IsClosed (D.E j) :=
  (safe_closed _ _).preimage (continuous_const_smul _)

theorem E_mass (ha : ∀ i, Accurate (T i) (e i)) (he : ∀ i, 0 < e i)
    (hu : ∀ i, e i < 1) (j : ℕ) : 1-2*e j ≤ m.real (D.E j) := by
  rw [E,(circle_scaling (D.positive j)).measureReal_preimage
    (safe_closed _ _).measurableSet.nullMeasurableSet]
  exact (safe_mass (ha j) (he j) (hu j)).le

theorem E_good {r : ℝ} (ha : ∀ i, Accurate (T i) (e i)) (he : Budget e r)
    (hu : ∀ i, e i < 1) :
    1-2*r < m.real (⋂ j, D.E j) ∧ ∀ᵐ x ∂m, ∀ᶠ j in atTop, x ∈ D.E j :=
  (he.scale (show (0:ℝ)<2 by norm_num)).good (fun j => (D.E_closed j).measurableSet)
    (D.E_mass ha he.positive hu)


theorem flip_error {j d : ℕ} (hd : d ∈ (T j).moves) {x : C1} (hx : x ∈ D.E j) :
    ‖wrap (D.F (j+1) (x+(P j*d) • a) - D.F (j+1) x) - half‖ < 4*e j := by
  have hh := ((T j).small d hd).2
  let u := (P j*d) • a
  have hp : |D.F j (x+u) - D.F j x| < e j := (D.move j).previous d hh x
  have he := (W j).shifts (D.q j • x) hx d hd _ ((D.move j).transport d hh)
  let f := (W j).w.atom (D.q j)
  rw [← smul_add] at he
  change ‖wrap (f (x+u) - f x) - half‖ < 3 * e j at he
  rw [D.F_succ,D.F_succ,add_sub_add_comm,map_add,add_sub_assoc]
  exact (norm_add_le _ _).trans_lt
    ((add_lt_add ((wrap_le _).trans_lt hp) he).trans_eq (by ring))

theorem vertical (he : Summable e) (hp : ∀ i, 0 < P i) {j d : ℕ}
    (hd : d ∈ (T j).moves) {x : C1} (hx : x ∈ D.E j) :
    ‖(P j*d) • b + wrap (orbitSum D.phi a (P j*d) x) - half‖ <
      5 * e j + remainder e j := by
  obtain ⟨hd₁,hd₂⟩ := (T j).small d hd
  let n := P j*d
  let v := orbitSum D.phi a n x
  let w := D.F (j+1) (x+n • a) - D.F (j+1) x
  have h1 : ‖n • b‖ < e j := (D.move j).vertical d hd₂
  have h2 : ‖wrap (v-w)‖ ≤ remainder e j :=
    (wrap_le _).trans (D.orbit_bound he (Nat.mul_pos (hp j) hd₁) (Nat.mul_le_mul_left _ hd₂.le) x)
  have h3 : ‖wrap w - half‖ < 4*e j := D.flip_error hd hx
  have h4 : n • b + wrap v - half = n • b + (wrap (v-w) + (wrap w-half)) := by
    rw [map_sub]; abel
  change ‖n • b + wrap v - half‖ < _
  rw [h4]
  apply (norm_add_le _ _).trans_lt
  apply (add_le_add le_rfl (norm_add_le _ _)).trans_lt
  linarith
end Score
end Witness.Torus
end
end

/-! ## Witness.RotorMotion -/

/-! Iterating the skew rotation; the same selected S as in the
measurable constructions yields convergence to the half-turn. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

theorem rotor_iterate (a b : C1) (g : C(C1,ℝ)) (n : ℕ) (p : Square) :
    advance (rotor a b g) n p =
      (p.1 + n • a, p.2 + (n • b + wrap (orbitSum g a n p.1))) := by
  induction n with
  | zero => simp [advance_zero, orbitSum]
  | succ n ih =>
    rw [advance_succ,rotor_step,ih]
    simp only [orbitSum,Finset.sum_range_succ,map_add,add_smul,one_smul]
    exact Prod.ext (add_assoc _ _ _) (by dsimp only; abel)

theorem H_distance (a b : C1) (g : C(C1,ℝ)) (n : ℕ) (p : Square) :
    dist (advance (rotor a b g) n p) (H p) = max ‖n • a‖
      ‖n • b + wrap (orbitSum g a n p.1) - half‖ := by
  rw [Prod.dist_eq,rotor_iterate,H]
  dsimp only
  rw [dist_self_add_left,dist_add_left,dist_eq_norm]



variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

def skewFunction (he : Summable e) : C(C1,ℝ) := ⟨D.phi,D.continuous he⟩

theorem H_pointwise (he : Summable e) (hp : ∀ j, 0 < P j)
    {p : Square} (h : ∀ᶠ j in atTop, p.1 ∈ D.E j) :
    Tendsto (fun n => advance (rotor a b (D.skewFunction he)) n p) (via (along T P))
      (𝓝 (H p)) := by
  have ht : Tendsto (fun j => 5*e j + remainder e j) atTop (𝓝 0) := by
    simpa using (he.tendsto_atTop_zero.const_mul 5).add (rem_limit he)
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  apply via_along
  filter_upwards [h,he.tendsto_atTop_zero.eventually (gt_mem_nhds hd),
    ht.eventually (gt_mem_nhds hd)] with j hj ha hb
  intro d hh
  rw [H_distance,max_lt_iff]
  exact ⟨((D.move j).horizontal d ((T j).small d hh).2).trans ha,
    (D.vertical he hp hh hj).trans hb⟩
end Score
end Witness.Torus
end
end

/-! ## Witness.Stripe -/

/-! The avoiding event is a compact rectangle. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def stripe (r : ℝ) := closedBall (0:C1) ((1/2 - 6*r)/2)

theorem stripe_mass {r : ℝ} (hr : 0 < r) (hu : r < 1/12) :
    m.real (stripe r) = 1/2 - 6*r := by
  rw [stripe,measureReal_def,AddCircle.volume_closedBall,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),min_eq_right (by linarith),
    ENNReal.toReal_ofReal (by linarith)]

theorem stripe_misses {r : ℝ} {y t : C1} (hy : y ∈ stripe r) (ht : ‖t-half‖ < 6*r) :
    y+t ∉ stripe r := by
  intro hz
  rw [stripe,mem_closedBall,dist_zero_right] at hy hz
  have h := norm_sub_le (y+t) y
  rw [add_sub_cancel_left] at h
  have hh := norm_sub_le t (t-half)
  rw [sub_sub_cancel,half_norm] at hh
  linarith



variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

variable {η : ℝ}
theorem avoids (he : Budget e (η/100)) (hη : 0 < η) (hu : η < 1/2)
    (ha : ∀ j, Accurate (T j) (e j)) (hp : ∀ j, 0 < P j) :
    ∃ K : Set Square, IsCompact K ∧
      Avoids (rotor a b (D.skewFunction he.sum)) (along T P) η K := by
  let r := η/100
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1/12 := by unfold r; linarith
  have hsmall (j) : e j < r := (he.sum.le_tsum j (fun i _ => (he.positive i).le)).trans_lt he.total
  let F := ⋂ j, D.E j
  have hf : IsClosed F := isClosed_iInter D.E_closed
  have hk : IsCompact (F ×ˢ stripe r) := hf.isCompact.prod isClosed_closedBall.isCompact
  refine ⟨_,hk,hk.measurableSet,?_,?_⟩
  · have h1 : 1-2*r < m.real F :=
      (D.E_good ha he (fun j => (hsmall j).trans (by linarith))).1
    change 1/2 - η < area.real (F ×ˢ stripe r)
    rw [measureReal_prod_prod,stripe_mass hr hr']
    have h2 := mul_lt_mul_of_pos_right h1 (show 0 < 1/2-6*r by linarith)
    unfold r at *
    nlinarith [sq_nonneg η]
  · rintro _ ⟨j,d,hd,rfl⟩
    apply Set.eq_empty_of_forall_notMem
    rintro p ⟨⟨hx,hy⟩,hc⟩
    have ht := D.vertical he.sum hp hd (mem_iInter.mp (show p.1 ∈ F from hx) j)
    have hb : remainder e j < r := (rem_le he.sum he.positive j).trans_lt he.total
    rw [mem_preimage,rotor_iterate] at hc
    exact stripe_misses hy (ht.trans (by linarith [hsmall j])) hc.2
end Score
end Witness.Torus
end
end

/-! ## Witness.ContinuousFlip -/

/-! Almost everywhere convergence of the maps gives strong convergence
of the Koopman operators. -/
section
noncomputable section
namespace Witness
open Filter MeasureTheory Set
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] {T : Dyn X} [T.measure.WeaklyRegular] {J : X → X} {S : Set ℕ}

theorem strong_of_ae (hm : MeasurePreserving J T.measure T.measure)
    (hi : Function.Involutive J)
    (h : ∀ᵐ x ∂T.measure, Tendsto (fun n => advance T n x) (via S) (𝓝 (J x))) :
    StrongFlip T.koopmanRep (pull hm hi) S := by
  intro f
  have hd := ContinuousMap.toLp_denseRange (α := X) (E := ℂ) (p := 2) (μ := T.measure)
    (𝕜 := ℂ) (by norm_num)
  refine closure_minimal ?_ (strong_closed _ _ _) (hd f)
  rintro _ ⟨g,rfl⟩
  let u := ContinuousMap.toLp 2 T.measure ℂ g
  have hg : ⇑u =ᵐ[T.measure] ⇑g := ContinuousMap.coeFn_toLp _ g
  have hu (n : ℕ) : ⇑(T.koopmanRep (atTime n) u) =ᵐ[T.measure]
      fun x => g (advance T n x) :=
    (koop_ae T (atTime n) u).trans ((T.preserves _).quasiMeasurePreserving.ae_eq_comp hg)
  have hv : ⇑(pull hm hi u) =ᵐ[T.measure] fun x => g (J x) :=
    (pull_ae hm hi u).trans (hm.quasiMeasurePreserving.ae_eq_comp hg)
  apply bounded_tendsto (‖g‖ + ‖g‖)
  · refine .of_forall fun n => ?_
    filter_upwards [hu n,hv] with x hx hy
    exact (norm_sub_le _ _).trans (add_le_add (hx ▸ g.norm_coe_le_norm _) (hy ▸ g.norm_coe_le_norm _))
  · filter_upwards [ae_all_iff.mpr hu,hv,h] with x hx hy hz
    rw [hy]
    exact ((g.continuous.tendsto _).comp hz).congr' (.of_forall fun n => (hx n).symm)
end Witness
end
end

/-! ## Witness.KronErgodic -/

section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : Dyn X} {R : Dyn Y} {π : X → Y}

theorem fixed_indicator {A : Set X} (ha : MeasurableSet A)
    (he : T.act step ⁻¹' A = A) :
    Eigen T.koopmanRep (indicatorConstLp 2 ha (measure_ne_top T.measure A) (1 : ℂ)) := by
  let f := indicatorConstLp 2 ha (measure_ne_top T.measure A) (1 : ℂ)
  have hg : ⇑f =ᵐ[T.measure] A.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  refine ⟨1,norm_one,?_⟩
  rw [one_smul]
  apply Lp.ext
  filter_upwards [koop_ae T step f,(T.preserves step).quasiMeasurePreserving.ae_eq_comp hg,hg]
    with x hx hy hz
  have hi : T.act step x ∈ A ↔ x ∈ A := Set.ext_iff.mp he x
  apply (hx.trans hy).trans
  apply Eq.trans _ hz.symm
  by_cases hx : x ∈ A
  · simp [hx,hi.mpr hx]
  · simp [hx,mt hi.mp hx]

theorem Kronecker.ergodic (h : Kronecker T R π) (hr : Ergodic (R.act step) R.measure) :
    Ergodic (T.act step) T.measure := by
  refine Ergodic.of_preimage_eq (T.preserves _) ?_
  intro A ha hi
  obtain ⟨g,hg,he⟩ := h.maximal _ (fixed_indicator ha hi)
  let B := {y | g y = 1}
  have hb : MeasurableSet B := measurableSet_eq_fun hg measurable_const
  have h₁ : ∀ᵐ x ∂T.measure, x ∈ A ↔ π x ∈ B := by
    have hh : A.indicator (fun _ => (1 : ℂ)) =ᵐ[T.measure] g ∘ π :=
      (indicatorConstLp_coeFn.symm.trans he)
    filter_upwards [hh] with x hx
    change x ∈ A ↔ (g ∘ π) x = 1
    rw [← hx]
    by_cases hx : x ∈ A <;> simp [hx]
  have h₂ : ∀ᵐ y ∂R.measure, R.act step y ∈ B ↔ y ∈ B := by
    rw [← h.law.map_eq]
    refine (ae_map_iff h.law.measurable.aemeasurable ?_).mpr ?_
    · have h1 := hb.preimage (R.preserves step).measurable
      change MeasurableSet {y | y ∈ R.act step ⁻¹' B ↔ y ∈ B}
      simp only [iff_iff_and_or_not_and_not]
      exact (h1.inter hb).union (h1.compl.inter hb.compl)
    · filter_upwards [h.intertwines,h₁,(T.preserves step).quasiMeasurePreserving.ae h₁]
        with x hx h2 h3
      rw [← hx,← h3,← h2]
      exact Set.ext_iff.mp hi x
  have heq : R.act step ⁻¹' B =ᵐ[R.measure] B := h₂.mono fun _ e => propext e
  rw [eventuallyEmptyOrUniv_iff]
  rcases hr.ae_mem_or_ae_notMem hb.nullMeasurableSet heq with hu|hu
  · left
    filter_upwards [h₁,h.law.quasiMeasurePreserving.ae hu] with x hx h' using hx.mpr h'
  · right
    filter_upwards [h₁,h.law.quasiMeasurePreserving.ae hu] with x hx h' using mt hx.mp h'
end Witness
end
end

/-! ## Witness.OdoKron -/

/-! In the two-point case, flip-invariant vectors come from the base. -/
section
noncomputable section
namespace Witness
open Filter MeasureTheory Set
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem coin_ae {P : ZMod 2 → Prop} (h : ∀ᵐ a ∂coin, P a) : ∀ a, P a := by
  intro a
  apply ae_iff_of_countable.mp h
  simp [coin,Measure.smul_apply]

theorem depends {f : X × ZMod 2 → ℂ} [IsProbabilityMeasure μ]
    (h : f ∘ swap =ᵐ[μ.prod coin] f) :
    f =ᵐ[μ.prod coin] (fun x => f (x,0)) ∘ Prod.fst := by
  have hb := Measure.ae_ae_of_ae_prod h
  have hm : MeasurePreserving Prod.fst (μ.prod coin) μ := measurePreserving_fst
  filter_upwards [hm.quasiMeasurePreserving.ae hb] with p hp
  obtain ⟨x,a⟩ := p
  have hu : f (x,1) = f (x,0) := by
    simpa [swap] using coin_ae hp 0
  change f (x,a) = f (x,0)
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl|rfl
  · rfl
  · exact hu

variable {C : Clock X} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem Placed.kronecker (h : Placed C T ε η) (hr : Recurring (along T C.P)) :
    Kronecker (C.Q T) C.R Prod.fst := by
  refine ⟨measurePreserving_fst (ν := coin),.of_forall ?_,C.discrete,?_⟩
  · intro p
    rw [Clock.Q,skew_step]
  · intro f hf
    have hJ := h.strong.fixed hr.colors hf
    let a : Lp ℂ 2 (C.R.measure.prod coin) := f
    have hJ' : pull (swap_measure C.R.measure) swap_twice a = a := hJ
    have he := pull_ae (swap_measure C.R.measure) swap_twice a
    rw [hJ'] at he
    exact ⟨fun x => a (x,0),
      (Lp.stronglyMeasurable a).measurable.comp (measurable_id.prodMk measurable_const),
      depends he.symm⟩

theorem Placed.ergodic (h : Placed C T ε η) (hr : Recurring (along T C.P)) :
    Ergodic ((C.Q T).act step) (C.Q T).measure :=
  (h.kronecker hr).ergodic C.unique.ergodic

end Witness
end
end

/-! ## Witness.Select -/

/-! Passing to a fast cofinal subsequence preserves the given system. -/
section
noncomputable section
namespace Witness.Clock
open MeasureTheory MeasurableSpace Filter
variable {X : Type*} [m : MeasurableSpace X] (C : Clock X)

def select (u : ℕ → ℕ) (hu : StrictMono u) : Clock X where
  R := C.R
  P := C.P ∘ u
  positive j := C.positive _
  grows := C.grows.comp hu.tendsto_atTop
  divides e := C.divides (hu.monotone e)
  read j := C.read (u j)
  measurable j := C.measurable _
  bound j := C.bound _
  compatible e := C.compatible (hu.monotone e)
  rotates j := C.rotates _
  generates := by
    apply le_antisymm
    · apply le_trans (le_of_eq C.exhausts.generates)
      apply generateFrom_le
      rintro _ ⟨j,B,rfl⟩
      refine measurableSet_generateFrom ⟨j,(fun n => n % C.P j) ⁻¹' B,?_⟩
      ext x
      simp only [Set.mem_preimage,C.compatible (show j ≤ u j from hu.id_le j)]
    · apply generateFrom_le
      rintro _ ⟨j,B,rfl⟩
      exact C.exhausts.meas ⟨u j,B,rfl⟩

/-- The lower bound can depend on the previous period. -/
theorem choose_fast (init : ℕ) (demand : ℕ → ℕ → ℕ) :
    ∃ (u : ℕ → ℕ) (hu : StrictMono u), init ≤ C.P (u 0) ∧
      ∀ j, demand j (C.P (u j)) ≤ (C.select u hu).radix j := by

  obtain ⟨k,hk⟩ := (C.grows.eventually (eventually_ge_atTop init)).exists
  have h (j i : ℕ) : ∃ k, i < k ∧ demand j (C.P i) * C.P i ≤ C.P k :=
    ((eventually_gt_atTop i).and (C.grows.eventually (eventually_ge_atTop _))).exists
  choose g hg hg' using h
  let u : ℕ → ℕ := Nat.rec k g
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun j => hg j (u j)
  refine ⟨u,hu,hk,fun j => ?_⟩
  exact (Nat.le_div_iff_mul_le (C.positive (u j))).mpr (hg' j (u j))

theorem placement {η : ℝ} {ε : ℕ → ℝ} {T : ℕ → Tile} (he : Budget ε η)
    (ht : ∀ j, Accurate (T j) (ε j)) (init : ℕ) (demand : ℕ → ℕ → ℕ) :
    ∃ (u : ℕ → ℕ) (hu : StrictMono u), Placed (C.select u hu) T ε η ∧
      init ≤ C.P (u 0) ∧ ∀ j, demand j (C.P (u j)) ≤ (C.select u hu).radix j := by
  choose b hb using fun j => exists_nat_gt (((T j).len : ℝ) / ε j)
  obtain ⟨u,hu,h0,hr⟩ := C.choose_fast init (fun j p => max (b j) (demand j p))
  refine ⟨u,hu,⟨he,ht,?_⟩,h0,fun j => (le_max_right _ _).trans (hr j)⟩
  intro j
  rw [mul_comm]
  exact (div_lt_iff₀ (he.positive j)).mp
    ((hb j).trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans (hr j))))
end Witness.Clock
end
end

/-! ## Katznelson.Defs -/

/-! Distances are natural numbers. The predicates below always ignore zero;
the constructed sets themselves exclude zero. -/
section
noncomputable section
namespace Katznelson
abbrev Torus := AddCircle (1 : ℝ)

def Hits {ι : Type} (α : ι → Torus) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ j, ‖n • α j‖ < ε

def Tests (R : Set ℕ) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ α : Fin d → Torus, ∃ n ∈ R, 0 < n ∧ Hits α ε n

def BohrRank (R : Set ℕ) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tests R d ε

def Bohr (R : Set ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → BohrRank R d

def Proper (R : Set ℕ) {C : Type} (c : ℤ → C) : Prop :=
  ∀ n ∈ R, 0 < n → ∀ x : ℤ, c (x + n) ≠ c x

def Colorable (R : Set ℕ) (q : ℕ) : Prop :=
  ∃ c : ℤ → Fin q, Proper R c

def ChromaticRec (R : Set ℕ) : Prop :=
  ∀ q, ¬ Colorable R q

def ChromaticNumber (R : Set ℕ) (q : ℕ) : Prop :=
  Colorable R q ∧ ∀ k < q, ¬ Colorable R k

def Syndetic (A : Set ℤ) : Prop :=
  ∃ F : Finset ℤ, ∀ t : ℤ, ∃ j ∈ F, t + j ∈ A

def Independent (A : Set ℤ) (R : Set ℕ) : Prop :=
  ∀ n ∈ R, 0 < n → ∀ x ∈ A, x + (n : ℤ) ∉ A

def DiffRec (R : Set ℕ) : Prop :=
  ∀ A : Set ℤ, Syndetic A → ¬ Independent A R

end Katznelson
end
end

/-! ## Katznelson.Cochain -/

/-! Appendix B, entirely discrete proof. We work dually with
augmented cochains on ordered lists. No distinctness condition is
imposed on vertices; this simplifies the prism formula. -/
section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X Y : Type} {p : ℕ}
abbrev Co (X : Type) (p : ℕ) := List X → ZMod p

def front (x : X) (f : Co X p) : Co X p := fun l => f (x::l)
def pull (u : X → Y) (f : Co Y p) : Co X p := fun l => f (l.map u)

def bd (f : Co X p) : Co X p
  | [] => 0
  | x::l => f l - bd (front x f) l

@[simp] theorem bd_nil (f : Co X p) : bd f [] = 0 := rfl
theorem bd_cons (f : Co X p) (x : X) (l : List X) :
    bd f (x::l) = f l - bd (front x f) l := rfl

theorem bd_add (f g : Co X p) : bd (f+g) = bd f + bd g := by
  funext l
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    simp only [Pi.add_apply,bd_cons,show front x (f+g) = front x f + front x g from rfl]
    rw [ih,Pi.add_apply]
    abel

theorem bd_sub (f g : Co X p) : bd (f-g) = bd f - bd g := by
  rw [eq_sub_iff_add_eq,← bd_add,sub_add_cancel]

theorem bd_mul (c : ZMod p) (f : Co X p) : bd (fun l => c * f l) = fun l => c * bd f l := by
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [bd_cons,bd_cons,mul_sub]
    exact congrArg (c*f l - ·) (ih (front x f))

theorem front_bd (x : X) (f : Co X p) : front x (bd f) = f - bd (front x f) := rfl

theorem bd_sq (f : Co X p) : bd (bd f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [bd_cons,front_bd,bd_sub,Pi.sub_apply,ih]
    simp

theorem bd_pull (u : X → Y) (f : Co Y p) : bd (pull u f) = pull u (bd f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [bd_cons,show front x (pull u f) = pull u (front (u x) f) from rfl,ih]
    rfl

theorem bd_congr {l : List X} {f g : Co X p}
    (h : ∀ r : List X, r.Sublist l → r.length+1 = l.length → f r = g r) :
    bd f l = bd g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [bd_cons,bd_cons,h l (List.Sublist.refl l |>.cons x) rfl]
    exact congrArg (g l - ·) (ih fun r hr he =>
      h (x::r) (hr.cons_cons x) (congrArg Nat.succ he))

end Katznelson.Hamming
end
end

/-! ## Katznelson.Prism -/

/-! A directed prism turns a path of vertex maps into a cochain
homotopy. Locality refers to the union of *two consecutive* images,
not to the union of all images along the path. -/
section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p : ℕ}

def prism (u v : X → X) (f : Co X p) : Co X p
  | [] => 0
  | x::l => f (u x :: v x :: l.map v) - prism u v (front (u x) f) l

theorem prism_add (u v : X → X) (f g : Co X p) :
    prism u v (f+g) = prism u v f + prism u v g := by
  funext l
  induction l generalizing f g with
  | nil => simp [prism]
  | cons x l ih =>
    simp only [Pi.add_apply,prism,show front (u x) (f+g) = front (u x) f + front (u x) g from rfl]
    rw [ih,Pi.add_apply]
    abel

theorem prism_sub (u v : X → X) (f g : Co X p) :
    prism u v (f-g) = prism u v f - prism u v g := by
  rw [eq_sub_iff_add_eq,← prism_add,sub_add_cancel]

theorem front_prism (u v : X → X) (x : X) (f : Co X p) :
    front x (prism u v f) = pull v (front (v x) (front (u x) f)) -
      prism u v (front (u x) f) := by
  funext l
  rw [front,prism]
  rfl

theorem prism_identity (u v : X → X) (f : Co X p) (l : List X) :
    bd (prism u v f) l + prism u v (bd f) l = pull v f l - pull u f l := by
  induction l generalizing f with
  | nil => simp [prism,pull]
  | cons x l ih =>
    rw [bd_cons,front_prism,bd_sub,bd_pull,Pi.sub_apply,prism.eq_2 u v (bd f),
      front_bd,prism_sub,Pi.sub_apply,bd_cons,bd_cons]
    specialize ih (front (u x) f)
    simp only [pull, List.map_cons] at ih ⊢
    change _ - (_ - _) + (f _ - (front (u x) f (l.map v) - _) - (_ - _)) =
      _ - front (u x) f (l.map u)
    rw [show bd (prism u v (front (u x) f)) l =
      _ from eq_sub_of_add_eq ih]
    abel

theorem prism_zero (u v : X → X) (f : Co X p) (l : List X)
    (h : ∀ r : List X, r.length = l.length+1 →
      (∀ y ∈ r, ∃ x ∈ l, u x = y ∨ v x = y) → f r = 0) : prism u v f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [prism,h _ (by simp) ?_,ih _ ?_,sub_zero]
    · intro r hr he
      apply h _ (by simp [hr])
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨x,by simp,Or.inl rfl⟩
      obtain ⟨a,ha,hb⟩ := he y hy
      exact ⟨a,List.mem_cons_of_mem _ ha,hb⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨x,by simp,Or.inl rfl⟩
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨x,by simp,Or.inr rfl⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact ⟨a,List.mem_cons_of_mem _ ha,Or.inr rfl⟩

end Katznelson.Hamming
end
end

/-! ## Katznelson.Contracts -/

/-! Local exactness from the controlled contraction. -/
section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p : ℕ}

inductive Contracts (B : ℕ → List X → Prop) (k : ℕ) : (X → X) → Prop
  | done (c : X) (ok : ∀ r, (∀ y ∈ r, y = c) → B (k+1) r) : Contracts B k (fun _ => c)
  | step {u v : X → X}
      (next : ∀ l, B k l → ∀ r : List X,
        (∀ y ∈ r, ∃ x ∈ l, u x = y ∨ v x = y) → B (k+1) r)
      (tail : Contracts B k v) : Contracts B k u

theorem Contracts.exact {B : ℕ → List X → Prop} {k n : ℕ} {u : X → X}
    (h : Contracts B k u) (f : Co X p)
    (hf : ∀ l, B (k+1) l → l.length = n+1 → bd f l = 0) :
    ∃ g : Co X p, ∀ l, B k l → l.length = n → pull u f l = bd g l := by
  induction h with
  | done c ok =>
    refine ⟨pull (fun _ => c) (front c f),fun l _ hl => ?_⟩
    rw [bd_pull,pull,pull,← sub_eq_zero,← bd_cons]
    apply hf _ (ok _ ?_) (by simp [hl])
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · rfl
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    rfl
  | @step u v next _ ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨g - prism u v f,fun l bl hl => ?_⟩
    have h := prism_identity u v f l
    rw [prism_zero u v _ _ (fun r hr e => hf r (next l bl r e) (by omega)), add_zero,
      hg l bl hl] at h
    rw [bd_sub,Pi.sub_apply,h,sub_sub_cancel]

end Katznelson.Hamming
end
end

/-! ## Katznelson.Cyclic -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p : ℕ}

structure Cyclic (X : Type) (p : ℕ) where
  S : ZMod p → X → X
  zeroS : ∀ x, S 0 x = x
  addS : ∀ a b x, S (a+b) x = S b (S a x)

theorem bd_sum {ι : Type} (s : Finset ι) (f : ι → Co X p) :
    bd (∑ t ∈ s, f t) = ∑ t ∈ s, bd (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using bd_sub (0 : Co X p) 0
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,bd_add,ih]

namespace Cyclic
variable (A : Cyclic X p)
def sh (t : ZMod p) (l : List X) := l.map (A.S t)

@[simp] theorem sh_zero (l : List X) : A.sh 0 l = l := by
  simp [sh,show A.S 0 = id from funext A.zeroS]

@[simp] theorem sh_len (t : ZMod p) (l : List X) : (A.sh t l).length = l.length :=
  List.length_map _

theorem sh_add (t u : ZMod p) (l : List X) : A.sh (t+u) l = A.sh u (A.sh t l) := by
  simp [sh,List.map_map,show A.S (t+u) = A.S u ∘ A.S t from funext (A.addS t u)]

variable [NeZero p]
def N (f : Co X p) : Co X p := ∑ t, pull (A.S t) f
def D (f : Co X p) : Co X p := f - pull (A.S 1) f
def op (i : ℕ) (f : Co X p) : Co X p := if i%2 = 0 then A.N f else A.D f

theorem N_eval (f : Co X p) (l : List X) : A.N f l = ∑ t, f (A.sh t l) := by
  simp only [N,Finset.sum_apply,pull,sh]

omit [NeZero p] in
theorem D_eval (f : Co X p) (l : List X) : A.D f l = f l - f (A.sh 1 l) := rfl

theorem N_D (f : Co X p) : A.N (A.D f) = 0 := by
  funext l
  simp only [N_eval,D_eval,← sh_add,sum_sub_distrib,Pi.zero_apply,sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun t => f (A.sh t l))).symm

theorem D_N (f : Co X p) : A.D (A.N f) = 0 := by
  funext l
  simp only [D_eval,N_eval,← sh_add,Pi.zero_apply,sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) (fun t => f (A.sh t l))).symm


theorem op_op (i : ℕ) (f : Co X p) : A.op i (A.op (i+1) f) = 0 := by
  by_cases e : i%2 = 0
  · simp [op,e,show (i+1)%2 ≠ 0 by omega,N_D]
  · simp [op,e,show (i+1)%2 = 0 by omega,D_N]

theorem bd_op (i : ℕ) (f : Co X p) : bd (A.op i f) = A.op i (bd f) := by
  unfold op
  split
  · simp only [N,bd_sum,bd_pull]
  · simp only [D,bd_sub,bd_pull]

theorem op_sub (i : ℕ) (f g : Co X p) : A.op i (f-g) = A.op i f - A.op i g := by
  funext l
  unfold op
  split
  · simp only [N_eval,Pi.sub_apply,sum_sub_distrib]
  · simp only [D_eval,Pi.sub_apply]
    abel

theorem op_congr (i : ℕ) {l : List X} {f g : Co X p}
    (h : ∀ t, f (A.sh t l) = g (A.sh t l)) : A.op i f l = A.op i g l := by
  unfold op
  split
  · simp only [N_eval,h]
  · rw [D_eval,D_eval,h 1,show f l = g l by simpa using h 0]

theorem N_nil (f : Co X p) : A.N f [] = 0 := by
  simp [N_eval,sh,ZMod.card,nsmul_eq_mul]

end Cyclic

end Katznelson.Hamming
end
end

/-! ## Katznelson.Kernels -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p : ℕ} [NeZero p]

def stepWt (a t : ZMod p) : ZMod p :=
  if (a+t).val < a.val then -1 else 0

theorem step_diff (a t : ZMod p) :
    stepWt a (t+1) - stepWt (a+1) t =
      (if t+1 = 0 then 1 else 0) - (if a.val+1 = p then 1 else 0) := by
  have ha := a.val_lt
  have h := (a+(t+1)).val_lt
  have he : (a+(t+1)).val = a.val ↔ t+1 = 0 :=
    (ZMod.val_injective p).eq_iff.trans add_eq_left
  have hv : (a+1).val = (a.val+1)%p := by
    rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  unfold stepWt
  rw [show a+1+t = a+(t+1) by abel,hv]
  simp only [← he]
  by_cases e : a.val+1 = p
  · rw [e,Nat.mod_self]
    split_ifs <;> first | omega | simp
  rw [Nat.mod_eq_of_lt (by omega : a.val+1 < p)]
  split_ifs <;> first | omega | simp

namespace Cyclic
variable (A : Cyclic X p)
def act (w : ZMod p → ZMod p) (f : Co X p) : Co X p :=
  ∑ t, fun l => w t * pull (A.S t) f l

theorem act_eval (w : ZMod p → ZMod p) (f : Co X p) (l : List X) :
    A.act w f l = ∑ t, w t * f (A.sh t l) := by
  simp only [act,Finset.sum_apply,pull,sh]

theorem bd_act (w : ZMod p → ZMod p) (f : Co X p) :
    bd (A.act w f) = A.act w (bd f) := by
  simp only [act,bd_sum,bd_mul,bd_pull]


theorem step_act (a : ZMod p) (f : Co X p) (l : List X) (h : A.N f l = 0) :
    A.act (stepWt a) f l - A.act (stepWt (a+1)) f (A.sh 1 l) = f l := by
  rw [act_eval,act_eval,← Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
    (fun t => stepWt a t * f (A.sh t l)), ← sum_sub_distrib]
  calc
    _ = ∑ t : ZMod p, ((if t = 0 then 1 else 0) -
        (if a.val+1 = p then (1 : ZMod p) else 0)) * f (A.sh t l) := by
      refine Eq.trans (b := ∑ t, ((if t+1 = 0 then 1 else 0) -
        (if a.val+1 = p then (1 : ZMod p) else 0)) * f (A.sh (t+1) l)) ?_ ?_
      · apply sum_congr rfl
        intro t _
        change stepWt a (t+1) * f (A.sh (t+1) l) - _ = _
        rw [← sh_add,add_comm (1 : ZMod p) t,← sub_mul,step_diff]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
        (fun t => ((if t = 0 then 1 else 0) - (if a.val+1 = p then 1 else 0)) *
          f (A.sh t l))
    _ = _ := by
      rw [N_eval] at h
      simp only [sub_mul, sum_sub_distrib, ← mul_sum,h,mul_zero,sub_zero]
      simp [ite_mul]


theorem stable {l : List X} {f : Co X p} (h : ∀ t, A.D f (A.sh t l) = 0)
    (t : ZMod p) : f (A.sh t l) = f l := by
  suffices ∀ n : ℕ, f (A.sh n l) = f l by simpa using this t.val
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e := h n
    rw [D_eval,← sh_add,sub_eq_zero] at e
    rw [Nat.cast_succ,← e,ih]

def wt (i : ℕ) (a t : ZMod p) : ZMod p :=
  if i%2 = 0 then (if a = 0 ∧ t = 0 then 1 else 0) else stepWt a t

def solve (b : List X → ZMod p) (i : ℕ) (f : Co X p) : Co X p :=
  fun l => A.act (wt i (b l)) f l

theorem solve_even {b : List X → ZMod p} {l : List X} {i : ℕ} (e : i%2 = 0)
    (hb : ∀ t, b (A.sh t l) = b l + t) (f : Co X p)
    (h : ∀ t, A.D f (A.sh t l) = 0) :
    A.op i (A.solve b i f) l = f l := by
  rw [op,ite_eq_left e,N_eval]
  have aux (t : ZMod p) : A.solve b i f (A.sh t l) =
      if t = -(b l) then f l else 0 := by
    by_cases z : b l + t = 0
    · have hu : t = -(b l) := eq_neg_of_add_eq_zero_right z
      simp [solve,act_eval,wt,e,hb,hu,ite_mul,A.stable h]
    · have hu : t ≠ -(b l) := fun he => z (by rw [he,add_neg_cancel])
      simp [solve,act_eval,wt,e,hb,z,hu]
  simp [aux]


theorem solve_next {b : List X → ZMod p} {l : List X} (i : ℕ)
    (hb : ∀ t, b (A.sh t l) = b l + t) (f : Co X p)
    (h : ∀ t, A.op i f (A.sh t l) = 0) :
    A.op (i+1) (A.solve b (i+1) f) l = f l := by
  by_cases e : i%2 = 0
  · have hn : A.N f l = 0 := by simpa only [op,e,ite_true,sh_zero] using h 0
    have ne : (i+1)%2 ≠ 0 := by omega
    have hw : wt (i+1) = stepWt (p:=p) := by funext a t; simp [wt,ne]
    simp only [op,ne,ite_false,D_eval,solve,hw,hb]
    exact A.step_act _ f l hn
  apply A.solve_even (by omega) hb
  simpa only [op,e,ite_false] using h

theorem act_zero (w : ZMod p → ZMod p) (f : Co X p) (l : List X)
    (h : ∀ t, f (A.sh t l) = 0) : A.act w f l = 0 := by
  simp [act_eval,h]

end Cyclic

end Katznelson.Hamming
end
end

/-! ## Katznelson.Chart -/

/-! A cyclic chart on a filtered family of ordered faces. The rank is an integer in [1,r] and the anchor is constant on inclusions of equal rank. -/
section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p r : ℕ} [NeZero p] {A : Cyclic X p} {B : ℕ → List X → Prop}

structure Filtration (A : Cyclic X p) (B : ℕ → List X → Prop) : Prop where
  inc : ∀ {i j l}, i ≤ j → B i l → B j l
  face : ∀ {i l l'}, B i l → List.Sublist l' l → B i l'
  inv : ∀ {i l}, B i l → ∀ t, B i (A.sh t l)
  contract : ∀ i, Contracts B i id
  base : ∃ x, B 0 [x]

structure Chart (A : Cyclic X p) (B : ℕ → List X → Prop) (r : ℕ) where
  b : List X → ZMod p
  rk : List X → ℕ
  bound : ∀ {l}, B r l → 0 < l.length → 1 ≤ rk l ∧ rk l ≤ r
  mono : ∀ {u l}, B r l → 0 < u.length → List.Sublist u l → rk u ≤ rk l
  same : ∀ {u l}, B r l → 0 < u.length → List.Sublist u l → rk u = rk l → b u = b l
  eqv : ∀ {l}, B r l → 0 < l.length → ∀ t, b (A.sh t l) = b l + t
  rank_inv : ∀ {l}, B r l → 0 < l.length → ∀ t, rk (A.sh t l) = rk l

namespace Chart
variable (C : Chart A B r)

def F : ℕ → Co X p
  | 0 => A.solve C.b 0 (fun _ => 1)
  | n+1 => A.solve C.b (n+1) (bd (F n))

theorem bottom {l : List X} (hl : B r l) (h : 0 < l.length) :
    A.op 0 (C.F 0) l = 1 := by
  rw [F]
  exact A.solve_even (by decide) (C.eqv hl h) (fun _ => 1) (by intro; exact sub_self _)

theorem relate (L : Filtration A B) (i : ℕ) {l : List X}
    (hl : B r l) (len : l.length = i+2) :
    A.op (i+1) (C.F (i+1)) l = bd (C.F i) l := by
  induction i generalizing l with
  | zero =>
    rw [F]
    apply A.solve_next _ (C.eqv hl (by omega))
    intro t
    rw [← A.bd_op,bd_congr (g:=fun _ => 1) (fun w hw ew =>
      C.bottom (L.face (L.inv hl t) hw) (by rw [Cyclic.sh_len,len] at ew; omega))]
    have e := A.sh_len t l
    generalize A.sh t l = v at e ⊢
    match v with
    | [] => rfl
    | [_] => simp at e; omega
    | [_,_] => simp [bd_cons,front]
    | _::_::_::_ => simp at e; omega
  | succ i ih =>
    rw [F]
    apply A.solve_next _ (C.eqv hl (by omega))
    intro t
    rw [← A.bd_op,bd_congr (g:=bd (C.F i)) (fun w hw ew =>
      ih (L.face (L.inv hl t) hw) (by rw [Cyclic.sh_len,len] at ew; omega)),bd_sq]
    rfl


theorem vanish (L : Filtration A B) (i : ℕ) {l : List X}
    (hl : B r l) (len : l.length = i+2) (rank : C.rk l ≤ i+1) :
    bd (C.F i) l = 0 := by
  induction i generalizing l with
  | zero =>
    rw [F,bd_congr (g:=fun _ => ∑ t, Cyclic.wt 0 (C.b l) t) ?_]
    · match l with
      | [] => rfl
      | [_] => simp at len
      | [_,_] => simp [bd_cons,front]
      | _::_::_::_ => simp at len
    intro w hw ew
    have k := (C.bound (L.face hl hw) (by omega)).1
    have q := C.mono hl (by omega : 0 < w.length) hw
    have f := C.same hl (by omega : 0 < w.length) hw (by omega)
    simp [Cyclic.solve,Cyclic.act_eval,f]
  | succ i ih =>
    rw [F,bd_congr (g:=A.act (Cyclic.wt (i+1) (C.b l)) (bd (C.F i))) ?_,A.bd_act,bd_sq]
    · simp [Cyclic.act_eval]
    intro w hw ew
    have z : 0 < w.length := by omega
    have q := C.mono hl z hw
    by_cases low : C.rk w ≤ i+1
    · have e (t : ZMod p) : bd (C.F i) (A.sh t w) = 0 :=
        ih (L.inv (L.face hl hw) t) (by rw [Cyclic.sh_len]; omega)
          (by rw [C.rank_inv (L.face hl hw) z]; exact low)
      rw [Cyclic.solve,A.act_zero _ _ _ e,A.act_zero _ _ _ e]
    rw [Cyclic.solve,C.same hl z hw (by omega)]

end Chart

end Katznelson.Hamming
end
end

/-! ## Katznelson.Descent -/

/-! Cyclic descent. This supplies the obstruction directly, without a topological equivariant mapping theorem. -/
section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p r : ℕ} [NeZero p] {A : Cyclic X p} {B : ℕ → List X → Prop}

namespace Chart
variable (C : Chart A B r)

theorem descend [Nontrivial (ZMod p)] (L : Filtration A B) (i : ℕ) (hi : i < r)
    (g : Co X p) (hg : ∀ l, B (i+1) l → l.length = i+2 → bd g l = 0)
    (ha : ∀ l, B i l → l.length = i+1 → A.op i (C.F i) l = A.op i g l) : False := by
  induction i generalizing g with
  | zero =>
    obtain ⟨v,hv⟩ := (L.contract 0).exact (n:=1) g hg
    obtain ⟨x,hx⟩ := L.base
    have h := ha _ hx rfl
    rw [C.bottom (L.inc (Nat.zero_le _) hx) (by simp),
      A.op_congr (g:=bd v) _ (fun t => by
        simpa [pull] using hv _ (L.inv hx t) (by simp)),
      ← A.bd_op,bd_cons,bd_nil,sub_zero] at h
    exact one_ne_zero (h.trans (A.N_nil _))
  | succ i ih =>
    obtain ⟨v,hv⟩ := (L.contract (i+1)).exact (n:=i+2) g hg
    apply ih (by omega) (C.F i - A.op (i+1) v)
    · intro l hl e
      rw [bd_sub,Pi.sub_apply,← C.relate L _ (L.inc hi.le hl) e,ha _ hl e,
        A.op_congr (g:=bd v) _ (fun t => by
          simpa [pull] using hv _ (L.inv hl t) (by simp [e])),A.bd_op,sub_self]
    intro l _ _
    rw [A.op_sub,A.op_op,sub_zero]

theorem impossible [Nontrivial (ZMod p)] (L : Filtration A B) (hr : 0 < r)
    (c : Chart A B r) : False := by
  apply c.descend L (r-1) (by omega) (c.F (r-1)) _ (fun _ _ _ => rfl)
  intro l hl len
  have h := L.inc (show r-1+1 ≤ r by omega) hl
  exact c.vanish L _ h len (by have := (c.bound h (by omega)).2; omega)

end Chart

end Katznelson.Hamming
end
end

/-! ## Katznelson.Wall -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {m p : ℕ} [NeZero p]

abbrev Wall (m p : ℕ) := Fin m → ZMod p → ZMod p

def rotate (g : ZMod p) (x : Wall m p) : Wall m p := fun i t => x i (t+g) + g

def rotors (m p : ℕ) : Cyclic (Wall m p) p where
  S := rotate
  zeroS := by intro x; funext i t; simp [rotate]
  addS := by intro a b x; funext i t; simp only [rotate,add_assoc,add_comm b a]

def Defect (l : List (Wall m p)) (i : Fin m) (t : ZMod p) : Prop :=
  ∃ x ∈ l, ∃ y ∈ l, x i t ≠ y i (t+1)

open Classical in
def faults (l : List (Wall m p)) : Finset (Fin m × ZMod p) :=
  univ.filter fun a => Defect l a.1 a.2

@[simp] theorem fault_iff {l : List (Wall m p)} {i : Fin m} {t : ZMod p} :
    (i,t) ∈ faults l ↔ Defect l i t := by simp [faults]

def fits (k : ℕ) (l : List (Wall m p)) : Prop := (faults l).card ≤ 3*k

omit [NeZero p] in
theorem defect_sh (l : List (Wall m p)) (i : Fin m) (t g : ZMod p) :
    Defect ((rotors m p).sh g l) i t ↔ Defect l i (t+g) := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨x,ex,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,ey,rfl⟩ := List.mem_map.mp hy
    refine ⟨x,ex,y,ey,?_⟩
    simpa [rotors,rotate,show t+1+g=t+g+1 by abel] using h
  rintro ⟨x,hx,y,hy,h⟩
  refine ⟨rotate g x,List.mem_map_of_mem hx,rotate g y,List.mem_map_of_mem hy,?_⟩
  simpa [rotate,show t+1+g=t+g+1 by abel] using h

theorem fits_sh {k : ℕ} {l : List (Wall m p)} (h : fits k l) (g : ZMod p) :
    fits k ((rotors m p).sh g l) := by
  apply le_trans _ h
  apply card_le_card_of_injOn (fun a : Fin m × ZMod p => (a.1,a.2+g))
  · rintro ⟨i,t⟩ ht
    exact fault_iff.mpr ((defect_sh l i t g).mp (fault_iff.mp ht))
  rintro ⟨i,t⟩ _ ⟨j,s⟩ _ h
  simpa using h

theorem fits_face {k : ℕ} {l u : List (Wall m p)} (h : fits k l) (e : List.Sublist u l) :
    fits k u := by
  refine (card_le_card ?_).trans h
  rintro ⟨i,t⟩ ht
  obtain ⟨x,hx,y,hy,hne⟩ := fault_iff.mp ht
  exact fault_iff.mpr ⟨x,e.subset hx,y,e.subset hy,hne⟩

theorem fits_zero (k : ℕ) (l : List (Wall m p)) (h : ∀ y ∈ l, y = 0) : fits k l := by
  have he : faults l = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,t⟩ ht
    obtain ⟨x,hx,y,hy,hne⟩ := fault_iff.mp ht
    exact hne (by rw [h x hx,h y hy]; rfl)
  simp [fits,he]

end Katznelson.Hamming
end
end

/-! ## Katznelson.Reset -/

/-! Erase vertices one slot at a time. Only the old seam and two adjacent slots can be new defects. -/
section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {m p : ℕ} [NeZero p]

def reset (a b : ℕ) (x : Wall m p) : Wall m p := fun i t =>
  if i.val < a ∨ i.val = a ∧ t.val < b then 0 else x i t

omit [NeZero p] in
theorem reset_start : reset 0 0 = (id : Wall m p → Wall m p) := by
  funext x i t
  simp [reset]

omit [NeZero p] in
theorem reset_end : reset m 0 = (fun _ : Wall m p => (0 : Wall m p)) := by
  funext x i t
  simp [reset,i.isLt]

theorem reset_next (a : ℕ) : reset a p = (reset (a+1) 0 : Wall m p → Wall m p) := by
  funext x i t
  simp only [reset]
  split_ifs <;> first | rfl | have := t.val_lt; omega

def seam (i : Fin m) (t : ZMod p) : Finset (Fin m × ZMod p) :=
  {(i,t),(i,t-1),(i,-1)}

omit [NeZero p] in
theorem seam_le (i : Fin m) (t : ZMod p) : (seam i t).card ≤ 3 := by
  unfold seam
  exact le_trans (card_insert_le _ _) (Nat.succ_le_succ
    ((card_insert_le _ _).trans (by simp)))

theorem reset_preserve (i : Fin m) (t : ZMod p) (j : Fin m) (s : ZMod p)
    (he : (j,s) ∉ seam i t)
    (x y : Wall m p) (h : x j s = y j (s+1)) (a b : ℕ)
    (ha : a = t.val ∨ a = t.val+1) (hb : b = t.val ∨ b = t.val+1) :
    reset i.val a x j s = reset i.val b y j (s+1) := by
  unfold reset
  rw [h]
  by_cases hj : j.val = i.val
  · have ji := Fin.ext hj
    subst j
    have e₁ : s.val ≠ t.val := fun e => he (by simp [seam,ZMod.val_injective p e])
    have e₂ : (s+1).val ≠ t.val := fun e =>
      he (by have w : s = t-1 := eq_sub_of_add_eq (ZMod.val_injective p e); simp [seam,w])
    have e₃ : (s+1).val ≠ 0 := fun e =>
      he (by have w : s = -1 := eq_neg_of_add_eq_zero_left ((ZMod.val_eq_zero _).mp e)
             simp [seam,w])
    have hv : (s+1).val = (s.val+1)%p := by
      rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    have hs := s.val_lt
    have u : s.val+1 < p := by
      by_contra! huv
      rw [show s.val+1=p by omega,Nat.mod_self] at hv
      contradiction
    rw [Nat.mod_eq_of_lt u] at hv
    split_ifs <;> first | rfl | omega
  split_ifs <;> first | rfl | omega


theorem fits_step (i : Fin m) (t : ZMod p) {k : ℕ} {l : List (Wall m p)}
    (bl : fits k l) (u : List (Wall m p))
    (hu : ∀ y ∈ u, ∃ x ∈ l, reset i.val t.val x = y ∨ reset i.val (t.val+1) x = y) :
    fits (k+1) u := by
  have H (y) (h : y ∈ u) : ∃ x ∈ l, ∃ a, (a = t.val ∨ a = t.val+1) ∧ reset i.val a x = y := by
    obtain ⟨x,hx,e|e⟩ := hu _ h
    · exact ⟨x,hx,_,Or.inl rfl,e⟩
    · exact ⟨x,hx,_,Or.inr rfl,e⟩
  have hs : faults u ⊆ faults l ∪ seam i t := by
    rintro ⟨j,s⟩ hj
    apply mem_union.mpr
    by_cases he : (j,s) ∈ seam i t
    · exact Or.inr he
    obtain ⟨x,hx,y,hy,hne⟩ := fault_iff.mp hj
    obtain ⟨v,hv,a,ha,rfl⟩ := H x hx
    obtain ⟨w,hw,b,hb,rfl⟩ := H y hy
    exact Or.inl (fault_iff.mpr ⟨v,hv,w,hw,fun e =>
      hne (reset_preserve i t j s he v w e a b ha hb)⟩)
  unfold fits
  rw [Nat.mul_succ]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add bl (seam_le i t)))

theorem wall_contract (k : ℕ) :
    Contracts (@fits m p _) k id := by
  suffices ∀ a ≤ m, Contracts (@fits m p _) k (reset a 0) by
    simpa only [reset_start] using this 0 (Nat.zero_le _)
  intro a ha
  induction ha using Nat.decreasingInduction with
  | self =>
    rw [reset_end]
    exact .done _ (fits_zero _)
  | of_succ a ha ih =>
    suffices ∀ b ≤ p, Contracts (@fits m p _) k (reset a b) from this 0 (Nat.zero_le _)
    intro b hb
    induction hb using Nat.decreasingInduction with
    | self => rwa [reset_next]
    | of_succ b hb ind =>
      refine .step ?_ ind
      intro l bl
      have h := fits_step ⟨a,ha⟩ (b : ZMod p) bl
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hb] at h
      exact h

theorem wall_filter : Filtration (rotors m p) fits where
  inc := fun e h => le_trans h (Nat.mul_le_mul_left 3 e)
  face := fits_face
  inv := fits_sh
  contract := wall_contract
  base := ⟨0,fits_zero _ _ (by simp)⟩

end Katznelson.Hamming
end
end

/-! ## Katznelson.Slot -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {p m K r : ℕ} [NeZero p]

def fiber (l : List (Wall m p)) (t : ZMod p) :=
  (faults l).filter fun a => a.2 = t

theorem small_fiber {l : List (Wall m p)} (h : fits r l) :
    ∃ t, (fiber l t).card ≤ 3*r/p := by
  by_contra! he
  have hsum : p * (3*r/p+1) ≤ (faults l).card := by
    rw [card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=univ) (fun _ _ => mem_univ _)]
    simpa only [fiber,sum_const,card_univ,ZMod.card,smul_eq_mul] using
      (Finset.sum_le_sum (s:=univ) (fun t _ => Nat.succ_le_of_lt (he t)))
  have hp : 0 < p := NeZero.pos p
  exact (Nat.not_lt_of_le (hsum.trans h))
    (by rw [mul_comm p,← Nat.div_lt_iff_lt_mul hp]; omega)

abbrev Word (m p : ℕ) := Fin m → ZMod p

def arc (a : ZMod p) (d : ℕ) (x y : Word m p) : Prop :=
  #{i | y i - x i ≠ a} ≤ d

def word (a : ZMod p) (x : Wall m p) (t : ZMod p) : Word m p :=
  fun i => (x i t + t) * a

omit [NeZero p] in
theorem word_rotate (a g : ZMod p) (x : Wall m p) (t : ZMod p) :
    word a (rotate g x) t = word a x (t+g) := by
  funext i
  simp only [word,rotate]
  ring

theorem arc_fiber (a : ZMod p) {d : ℕ} {l : List (Wall m p)} {t : ZMod p}
    (h : (fiber l t).card ≤ d) {x y} (hx : x ∈ l) (hy : y ∈ l) :
    arc a d (word a x t) (word a y (t+1)) := by
  apply le_trans _ h
  apply card_le_card_of_injOn (fun i => (i,t))
  · intro i hi
    refine mem_filter.mpr ⟨fault_iff.mpr ⟨x,hx,y,hy,?_⟩,rfl⟩
    intro he
    apply (mem_filter.mp hi).2
    simp only [word,he]
    ring
  intro i _ j _ he
  exact congrArg Prod.fst he

end Katznelson.Hamming
end
end

/-! ## Katznelson.Marks -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {m p K : ℕ} [NeZero p]
abbrev Mark (p K : ℕ) := Finset (ZMod p × Fin K)

open Classical in
def tag (a : ZMod p) (c : Word m p → Fin K) (l : List (Wall m p)) : Mark p K :=
  univ.filter fun z => ∃ x ∈ l, c (word a x z.1) = z.2

def move (g : ZMod p) (u : Mark p K) : Mark p K :=
  univ.filter fun z => (z.1+g,z.2) ∈ u

@[simp] theorem mem_move {u : Mark p K} {g t : ZMod p} {k : Fin K} :
    (t,k) ∈ move g u ↔ (t+g,k) ∈ u := by simp [move]

@[simp] theorem mem_tag {l : List (Wall m p)} {a t : ZMod p}
    {c : Word m p → Fin K} {k : Fin K} :
    (t,k) ∈ tag a c l ↔ ∃ x ∈ l, c (word a x t) = k := by simp [tag]

@[simp] theorem move_zero (u : Mark p K) : move 0 u = u := by
  ext ⟨t,k⟩
  simp

theorem move_add (g h : ZMod p) (u : Mark p K) :
    move g (move h u) = move (g+h) u := by
  ext ⟨t,k⟩
  simp [add_assoc]

theorem move_card (g : ZMod p) (u : Mark p K) : (move g u).card = u.card := by
  apply card_bij (fun z _ => (z.1+g,z.2))
  · rintro ⟨t,k⟩ h
    exact mem_move.mp h
  · rintro ⟨t,k⟩ _ ⟨s,b⟩ _ h
    simpa using h
  rintro ⟨t,k⟩ h
  exact ⟨(t-g,k),by simpa using h,by simp⟩

theorem tag_sh (a : ZMod p) (c : Word m p → Fin K) (l : List (Wall m p)) (g : ZMod p) :
    tag a c ((rotors m p).sh g l) = move g (tag a c l) := by
  ext ⟨t,k⟩
  simp only [mem_tag,mem_move,Cyclic.sh,rotors]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨y,hy,by rwa [word_rotate] at he⟩
  rintro ⟨x,hx,he⟩
  exact ⟨_,List.mem_map_of_mem hx,by rwa [word_rotate]⟩

theorem tag_mono (a : ZMod p) (c : Word m p → Fin K) {u l : List (Wall m p)}
    (h : List.Sublist u l) : tag a c u ⊆ tag a c l := by
  rintro ⟨t,k⟩ ht
  obtain ⟨x,hx,hc⟩ := mem_tag.mp ht
  exact mem_tag.mpr ⟨x,h.subset hx,hc⟩

end Katznelson.Hamming
end
end

/-! ## Katznelson.Thin -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {m p K r : ℕ} [NeZero p]

def Thin (u : Mark p K) : Prop := ∃ t, ∀ k, (t,k) ∈ u → (t+1,k) ∉ u

def Active (u : Mark p K) : Prop := ∀ t, ∃ k, (t,k) ∈ u

theorem tagged {a : ZMod p} {c : Word m p → Fin K} {l : List (Wall m p)}
    (hc : ∀ x y, arc a (3*r/p) x y → c x ≠ c y) (h : fits r l) :
    Thin (tag a c l) := by
  obtain ⟨t,ht⟩ := small_fiber h
  refine ⟨t,fun k h₁ h₂ => ?_⟩
  obtain ⟨x,hx,hk⟩ := mem_tag.mp h₁
  obtain ⟨y,hy,hy'⟩ := mem_tag.mp h₂
  exact hc _ _ (arc_fiber _ ht hx hy) (hk.trans hy'.symm)

theorem active_tag (a : ZMod p) (c : Word m p → Fin K) {l : List (Wall m p)}
    (hl : 0 < l.length) : Active (tag a c l) := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hl
  exact fun _ => ⟨_,mem_tag.mpr ⟨x,hx,rfl⟩⟩

omit [NeZero p] in
theorem Active.pos {u : Mark p K} (h : Active u) : 1 ≤ u.card := by
  obtain ⟨k,hk⟩ := h 0
  exact card_pos.mpr ⟨_,hk⟩

theorem Thin.bound {u : Mark p K} (h : Thin u) : u.card ≤ K * (p-1) := by
  obtain ⟨t,ht⟩ := h
  let f (k : Fin K) := (if (t,k) ∈ u then t+1 else t,k)
  have he : ∀ k, f k ∈ uᶜ := by
    intro k
    rw [mem_compl]
    unfold f
    split
    · exact ht k (by assumption)
    assumption
  have hi : K ≤ (uᶜ).card := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_le_card_of_injOn (s:=univ) (t:=uᶜ) f (fun k _ => he k)
        (fun _ _ _ _ eq => congrArg Prod.snd eq))
  have heq := card_add_card_compl u
  rw [Fintype.card_prod,ZMod.card,Fintype.card_fin] at heq
  rw [Nat.mul_sub,Nat.mul_one,mul_comm K p]
  omega

end Katznelson.Hamming
end
end

/-! ## Katznelson.Anchor -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

section
variable {p K : ℕ} [NeZero p]

def orbit (u : Mark p K) : Set (Mark p K) := Set.range (fun t => move t u)

theorem orbit_nonempty (u : Mark p K) : (orbit u).Nonempty := ⟨_,0,rfl⟩

theorem orbit_eq (u : Mark p K) (g : ZMod p) : orbit (move g u) = orbit u := by
  ext v
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t+g,(move_add t g u).symm⟩
  rintro ⟨t,rfl⟩
  exact ⟨t-g,by simp [move_add]⟩

def pick (s : Set (Mark p K)) (h : s.Nonempty) := h.some

def anchor (u : Mark p K) : ZMod p := -Classical.choose
  (show ∃ g, move g u = pick _ (orbit_nonempty u) from (orbit_nonempty u).some_mem)

theorem anchor_spec (u : Mark p K) : move (-anchor u) u = pick _ (orbit_nonempty u) := by
  rw [anchor,neg_neg]
  exact Classical.choose_spec (show ∃ g, move g u = pick _ (orbit_nonempty u) from
    (orbit_nonempty u).some_mem)

end
section
variable {p K : ℕ} [Fact p.Prime]

theorem move_free {u : Mark p K} (h : Thin u) (b : Active u)
    {g : ZMod p} (e : move g u = u) : g = 0 := by
  by_contra hg
  have aux (n : ℕ) : move ((n : ZMod p)*g) u = u := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,← move_add,e,ih]
  have he : move 1 u = u := by simpa [inv_mul_cancel₀ hg] using aux (g⁻¹).val
  obtain ⟨t,ht⟩ := h
  obtain ⟨k,hk⟩ := b t
  exact ht k hk (mem_move.mp (by rw [he]; exact hk))

theorem anchor_eqv {u : Mark p K} (h : Thin u) (b : Active u) (g : ZMod p) :
    anchor (move g u) = anchor u + g := by
  have e : move (-anchor (move g u)) (move g u) = move (-anchor u) u := by
    rw [anchor_spec,anchor_spec]
    exact (show ∀ (s t : Set (Mark p K)) (hs : s.Nonempty) (ht : t.Nonempty),
      s = t → pick s hs = pick t ht from fun _ _ _ _ he => by subst he; rfl)
      _ _ _ _ (orbit_eq u g)
  rw [move_add] at e
  have w := congrArg (move (anchor u)) e
  rw [move_add, move_add, add_neg_cancel,move_zero] at w
  have := move_free h b w
  calc
    _ = anchor (move g u) + (anchor u + (-anchor (move g u) + g)) := by rw [this,add_zero]
    _ = _ := by abel

end

end Katznelson.Hamming
end
end

/-! ## Katznelson.Hamming -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {p K m : ℕ} [Fact p.Prime]

def color_chart {a : ZMod p} {c : Word m p → Fin K}
    (hc : ∀ x y, arc a (3*(K*(p-1))/p) x y → c x ≠ c y) :
    Chart (rotors m p) fits (K*(p-1)) where
  b l := anchor (tag a c l)
  rk l := (tag a c l).card
  bound := fun h e => ⟨(active_tag a c e).pos,(tagged hc h).bound⟩
  mono := fun _ _ hu => card_le_card (tag_mono _ _ hu)
  same := fun _ _ hu he => congrArg anchor
    (eq_of_subset_of_card_le (tag_mono _ _ hu) (le_of_eq he.symm))
  eqv := fun h e t => by
    rw [tag_sh]
    exact anchor_eqv (tagged hc h) (active_tag a c e) t
  rank_inv := fun _ _ t => by rw [tag_sh,move_card]

theorem collision {d : ℕ} (hK : 0 < K) (hd : 3*(K*(p-1))/p ≤ d)
    (a : ZMod p) (c : Word m p → Fin K) :
    ∃ x y, arc a d x y ∧ c x = c y := by
  by_contra! he
  exact Chart.impossible wall_filter
    (Nat.mul_pos hK (Nat.sub_pos_of_lt (Fact.out (p:=p.Prime)).one_lt))
    (color_chart (a:=a) (c:=c) fun x y h => he x y (le_trans h hd))

theorem budget_bound (hK : 0 < K) : 3*(K*(p-1))/p ≤ 3*K-1 := by
  have hp : 0 < p := NeZero.pos p
  have h : 3*(K*(p-1))/p < 3*K := by
    rw [Nat.div_lt_iff_lt_mul hp,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

/-- Appendix B (uniform exception budget). A conflicting directed edge
is necessarily a conflicting edge of the underlying undirected graph.
The proof even handles a single color. -/
theorem uniform_exception (hK : 2 ≤ K) {a : ZMod p} (ha : a ≠ 0)
    {d : ℕ} (hd : 3*(K*(p-1))/p ≤ d) (hm : d < m) :
    3*(K*(p-1))/p ≤ 3*K-1 ∧ ∀ c : Word m p → Fin K,
      ∃ x y, x ≠ y ∧ arc a d x y ∧ c x = c y := by
  refine ⟨budget_bound (by omega),fun c => ?_⟩
  obtain ⟨x,y,e,h⟩ := collision (by omega : 0 < K) hd a c
  refine ⟨x,y,?_,e,h⟩
  rintro rfl
  simp [arc,Ne.symm ha] at e
  omega

end Katznelson.Hamming
end
end

/-! ## Witness.Mask -/

/-! A mask at level d is a periodic binary function on residues modulo
64^d. These are the dyadic cells at every sixth level, in tree order. -/
section
noncomputable section
namespace Witness
open Finset Filter
abbrev Bit := ZMod 2
def width (d : ℕ) : ℕ := 64^d
theorem width_pos (d : ℕ) : 0 < width d := by unfold width; positivity
theorem width_dvd {d h : ℕ} (e : d ≤ h) : width d ∣ width h := pow_dvd_pow _ e
abbrev Cell (d : ℕ) := Fin (width d)
def cell (d i : ℕ) : Cell d := ⟨i % width d, Nat.mod_lt _ (width_pos _)⟩
@[simp] theorem cell_val {d : ℕ} (i : Cell d) : cell d i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)
theorem cell_refine {d h : ℕ} (e : d ≤ h) (i : ℕ) : cell d (cell h i).val = cell d i :=
  Fin.ext (Nat.mod_mod_of_dvd _ (width_dvd e))

def AtLevel (f : ℕ → Bit) (d : ℕ) := ∀ i, f (cell d i).val = f i
theorem AtLevel.mono {f : ℕ → Bit} {d h : ℕ} (hf : AtLevel f d) (e : d ≤ h) :
    AtLevel f h := by
  intro i
  rw [← hf (cell h i).val,cell_refine e,hf]

def masks : AddSubgroup (ℕ → Bit) where
  carrier := {f | ∃ d, AtLevel f d}
  zero_mem' := ⟨0,fun _ => rfl⟩
  add_mem' := by
    rintro f k ⟨d,hd⟩ ⟨h,hh⟩
    refine ⟨max d h,fun i => ?_⟩
    exact congrArg₂ (· + ·) (hd.mono (le_max_left _ _) i) (hh.mono (le_max_right _ _) i)
  neg_mem' := by
    rintro f ⟨d,h⟩
    exact ⟨d,fun i => congrArg Neg.neg (h i)⟩
abbrev Mask := ↥masks
abbrev Word (d : ℕ) := Cell d → Bit
def leaf {d : ℕ} (a : Word d) : Mask :=
  ⟨fun i => a (cell d i), d, fun i => congrArg a (cell_refine le_rfl i)⟩

instance : Countable Mask := by
  let q : (Σ d, Word d) → Mask := fun a => leaf a.2
  have h : Function.Surjective q := by
    intro f
    obtain ⟨d,hd⟩ := f.property
    exact ⟨⟨d,fun i => f.val i.val⟩,Subtype.ext (funext hd)⟩
  exact h.countable

abbrev Path := ∀ d : ℕ, Word d
def price (d : ℕ) : ℝ := (1/2)^d
theorem price_pos (d : ℕ) : 0 < price d := by unfold price; positivity
def charge (a : Bit) (d : ℕ) : ℝ := if a = 0 then 0 else price d
def cost (b : Path) (n : ℕ) : ℝ := ∑ d ∈ range n, ∑ i, charge (b d i) d
def traceAt (b : Path) (n i : ℕ) : Bit := ∑ d ∈ range n, b d (cell d i)

def gauge : Gauge Mask where
  ok f δ := ∀ᶠ h : ℕ in atTop, ∃ b : Path,
    (∀ i, f.val i = traceAt b (h+1) i) ∧ cost b (h+1) ≤ δ
  zero := Eventually.of_forall fun h => ⟨0,by simp [traceAt],by simp [cost,charge]⟩
  mono := by
    intro f a b ha hab
    filter_upwards [ha] with h hh
    obtain ⟨p,hp,hq⟩ := hh
    exact ⟨p,hp,hq.trans hab⟩
  add := by
    intro f k a b hf hk
    filter_upwards [hf,hk] with h hf hk
    obtain ⟨x,hx,hu⟩ := hf
    obtain ⟨y,hy,hv⟩ := hk
    refine ⟨x+y,?_,le_trans ?_ (add_le_add hu hv)⟩
    · intro i
      change f.val i + k.val i = _
      simp [hx,hy,traceAt,sum_add_distrib]
    · unfold cost
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro d _
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      simp only [Pi.add_apply,charge]
      have := price_pos d
      split_ifs <;> grind

def full : Mask := ⟨fun _ => 1,0,fun _ => rfl⟩
end Witness
end
end

/-! ## Witness.Signs -/

/-! Finite Rademacher sums. No independence is taken as a hypothesis:
pairing words differing in one coordinate proves the moment recursions. -/
section
noncomputable section
namespace Witness
open Finset
def sign (x : Bit) : ℝ := if x = 0 then 1 else -1

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact .inl rfl
  · exact .inr rfl
@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]
theorem sign_sq (x : Bit) : sign x ^ 2 = 1 := by
  rcases bit_cases x with rfl|rfl <;> norm_num
@[simp] theorem abs_sign (x : Bit) : |sign x| = 1 := by
  rcases bit_cases x with rfl|rfl <;> simp
theorem sign_add (x y : Bit) : sign (x+y) = sign x * sign y := by
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;>
    simp [show (1:Bit)+1 = 0 by decide]

variable {I : Type} [DecidableEq I]
def score (S : Finset I) (x : I → Bit) : ℝ := ∑ i ∈ S, sign (x i)
def switchAt (i : I) : (I → Bit) ≃ (I → Bit) :=
  Equiv.addRight (fun j => if j = i then 1 else 0)

theorem score_switch {S : Finset I} {i : I} (hi : i ∉ S) (x : I → Bit) :
    score (insert i S) (switchAt i x) = score S x - sign (x i) := by
  have e : score S (switchAt i x) = score S x := by
    apply sum_congr rfl
    intro j hj
    have hn : j ≠ i := fun e => hi (e ▸ hj)
    simp [switchAt,hn]
  change (∑ j ∈ insert i S, sign (switchAt i x j)) = _
  rw [sum_insert hi,show (∑ j ∈ S, sign (switchAt i x j)) = score S x from e]
  simp [switchAt,sign_add]
  ring

theorem score_insert {S : Finset I} {i : I} (hi : i ∉ S) (x : I → Bit) :
    score (insert i S) x = score S x + sign (x i) := by
  simp [score,hi,add_comm]

end Witness
end
end

/-! ## Witness.Moments -/

section
noncomputable section
namespace Witness
open Finset
variable {I : Type} [DecidableEq I] [Fintype I]
abbrev mass (I : Type) [DecidableEq I] [Fintype I] := (Fintype.card (I → Bit) : ℝ)

theorem pair_sum {S : Finset I} {i : I} (hi : i ∉ S) (f g : ℝ → ℝ)
    (h : ∀ (a : ℝ) (b : Bit), f (a+sign b) + f (a-sign b) = 2*g a) :
    ∑ x : I → Bit, f (score (insert i S) x) = ∑ x : I → Bit, g (score S x) := by
  let F := fun x => f (score (insert i S) x)
  have eq : ∑ x, F (switchAt i x) = ∑ x, F x := Fintype.sum_equiv (switchAt i) _ _ (fun _ => rfl)
  have eq' : ∑ x, F x + ∑ x, F (switchAt i x) = 2 * ∑ x, g (score S x) := by
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro x _
    unfold F
    rw [score_switch hi,score_insert hi]
    exact h _ _
  rw [eq] at eq'
  change ∑ x, F x = _
  linarith

theorem second (S : Finset I) :
    ∑ x : I → Bit, score S x ^ 2 = (S.card : ℝ) * mass I := by
  induction S using Finset.induction_on with
  | empty => simp [score]
  | @insert i s hi ih =>
    rw [pair_sum hi (fun a => a^2) (fun a => a^2+1) (by
      intro a b; rcases bit_cases b with rfl|rfl <;> simp <;> ring)]
    rw [sum_add_distrib,ih,card_insert_of_notMem hi]
    simp [mass]
    ring

theorem fourth (S : Finset I) :
    ∑ x : I → Bit, score S x ^ 4 = (3*(S.card : ℝ)^2 - 2*S.card) * mass I := by
  induction S using Finset.induction_on with
  | empty => simp [score]
  | @insert i s hi ih =>
    rw [pair_sum hi (fun a => a^4) (fun a => a^4 + 6*a^2 + 1) (by
      intro a b; rcases bit_cases b with rfl|rfl <;> simp <;> ring)]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,ih,second,card_insert_of_notMem hi]
    simp [mass]
    ring
end Witness
end
end

/-! ## Witness.Cells -/

/-! The residue classes at one level form a partition. -/
section
noncomputable section
namespace Witness
open Finset

def fibre (h : ℕ) {d : ℕ} (i : Cell d) := univ.filter (fun j : Cell h => cell d j.val = i)
theorem sum_partition {h d : ℕ} (f : Cell h → ℝ) :
    ∑ i : Cell d, ∑ j ∈ fibre h i, f j = ∑ j, f j :=
  sum_fiberwise univ (fun j : Cell h => cell d j.val) f

theorem width_add (d k : ℕ) : width (d+k) = width d * width k := pow_add _ _ _

theorem fibre_size {h d : ℕ} (i : Cell d) (hd : d ≤ h) :
    (fibre h i).card ≤ width (h-d) := by
  rw [← card_range (width (h-d))]
  refine card_le_card_of_injOn (fun j : Cell h => j.val / width d) ?_ ?_
  · intro j _
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (width_pos _),← width_add,Nat.sub_add_cancel hd]
    exact j.isLt
  · intro x hx y hy e
    have eq := congrArg Fin.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    change x.val % width d = y.val % width d at eq
    change x.val / width d = y.val / width d at e
    apply Fin.ext
    rw [← Nat.mod_add_div x.val (width d),eq,e,Nat.mod_add_div]

def root (h : ℕ) : ℝ := 8^h
theorem root_pos (h : ℕ) : 0 < root h := by unfold root; positivity
theorem root_sq (h : ℕ) : root h ^ 2 = width h := by
  unfold root width
  rw [← pow_mul,mul_comm, pow_mul]
  push_cast
  norm_num

theorem root_large {a : ℝ} : ∀ᶠ h : ℕ in Filter.atTop, a < root h :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 8 by norm_num)).eventually
    (Filter.eventually_gt_atTop a)

theorem level_ratio (d : ℕ) :
    (width d : ℝ) * (price d)^4 * (1/4 : ℝ)^d = 1 := by
  unfold width price
  rw [← pow_mul,mul_comm d,pow_mul]
  push_cast
  rw [← mul_pow, ← mul_pow]
  norm_num

end Witness
end
end

/-! ## Katznelson.Central -/

/-! A polynomial saving in the middle layer of the cube. -/
section
namespace Katznelson.FiniteRotation
open Finset

theorem middle_even (n : ℕ) : (n+1) * n.centralBinom ^ 2 ≤ (4^n)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < n+1 by omega) 2)
    calc
      _ = (n+2) * ((n+1) * (n+1).centralBinom)^2 := by ring
      _ = ((n+2) * (2 * (2*n+1))^2) * n.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ ((n+1)^2 * 16 * (n+1)) * n.centralBinom^2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = (n+1)^2 * 16 * ((n+1) * n.centralBinom^2) := by ring
      _ ≤ (n+1)^2 * 16 * (4^n)^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ (4:ℕ)]; ring

theorem middle_odd (n : ℕ) : (2*n+1).choose n ≤ 2 * n.centralBinom := by
  cases n with
  | zero => decide
  | succ n =>
    rw [Nat.choose_succ_succ]
    exact (add_le_add (Nat.choose_le_centralBinom _ _) (Nat.choose_le_centralBinom _ _)).trans
      (two_mul _).symm.le

theorem middle (k : ℕ) :
    (k/2 + 1) * k.choose (k/2) ^ 2 ≤ (2^k)^2 := by
  obtain ⟨n,rfl|rfl⟩ : ∃ n, k = 2*n ∨ k = 2*n+1 := ⟨k/2,by omega⟩
  · rw [show 2*n/2=n by omega,← Nat.centralBinom_eq_two_mul_choose,
      pow_mul (2:ℕ)]
    exact middle_even n
  rw [show (2*n+1)/2=n by omega,pow_succ (2:ℕ),pow_mul (2:ℕ)]
  calc
    _ ≤ (n+1) * (2 * n.centralBinom)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (middle_odd n) _)
    _ = ((n+1)*n.centralBinom^2)*4 := by ring
    _ ≤ (4^n)^2*4 := Nat.mul_le_mul_right _ (middle_even n)
    _ = _ := by rw [mul_pow]; rfl

end Katznelson.FiniteRotation
end

/-! ## Witness.Anti -/

/-! Anti-concentration for the majority threshold, using the elementary
middle-binomial estimate in the Katznelson library. -/
section
noncomputable section
namespace Witness
open Finset
variable {I : Type} [Fintype I]

def zeros (x : I → Bit) := univ.filter (fun i => x i = 0)

theorem zeros_injective : Function.Injective (zeros (I := I)) := by
  intro x y e
  funext i
  have h : x i = 0 ↔ y i = 0 := by
    rw [← show i ∈ zeros x ↔ x i = 0 by simp [zeros], e]
    simp [zeros]
  rcases bit_cases (x i) with hx|hx
  · exact hx.trans (h.mp hx).symm
  · rcases bit_cases (y i) with hy|hy
    · exact (h.mpr hy).trans hy.symm
    · exact hx.trans hy.symm

theorem total_sign (x : I → Bit) :
    score univ x = 2 * ((zeros x).card : ℝ) - Fintype.card I := by
  have h (i : I) : sign (x i) = 2 * (if x i = 0 then (1 : ℝ) else 0) - 1 := by
    by_cases hi : x i = 0 <;> norm_num [sign,hi]
  simp only [score,h,sum_sub_distrib,← mul_sum,sum_boole,zeros,sum_const,nsmul_eq_mul,
    mul_one,card_univ]

theorem short_card {s : Finset ℕ} {N R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i ∈ s, |2*(i : ℝ) - N| ≤ R) : (s.card : ℝ) ≤ R+1 := by
  rcases eq_empty_or_nonempty s with rfl | hn
  · simp; linarith
  let a := s.min' hn
  let b := s.max' hn
  have ha : a ∈ s := min'_mem s hn
  have hb : b ∈ s := max'_mem s hn
  have hab : a ≤ b := min'_le _ _ hb
  have cnt : s.card ≤ b-a+1 := by
    rw [← card_range (b-a+1)]
    refine card_le_card_of_injOn (fun i => i-a) ?_ ?_
    · intro i hi
      have hi' : i ≤ b := le_max' _ _ hi
      exact mem_range.mpr (show i-a < b-a+1 by omega)
    · intro i hi j hj he
      have hi' : a ≤ i := min'_le _ _ hi
      have hj' : a ≤ j := min'_le _ _ hj
      change i-a = j-a at he
      omega
  have le : (s.card : ℝ) ≤ ↑(b-a+1) := by exact_mod_cast cnt
  rw [Nat.cast_add_one, Nat.cast_sub hab] at le
  linarith [(abs_le.mp (h a ha)).1,(abs_le.mp (h b hb)).2]

theorem middle_root (h : ℕ) :
    root h * ((width h).choose (width h / 2) : ℝ) ≤ 2 * mass (Cell h) := by
  let n := width h
  let c : ℝ := (n.choose (n / 2) : ℝ)
  have hmass : mass (Cell h) = (2:ℝ)^n := by
    simp [mass,Cell,Bit,ZMod.card,n]
  have hb : (↑(n/2+1) : ℝ)*c^2 ≤ ((2:ℝ)^n)^2 := by
    unfold c
    exact_mod_cast Katznelson.FiniteRotation.middle n
  have hn : (n : ℝ) ≤ 4 * ↑(n/2+1) := by exact_mod_cast (show n ≤ 4*(n/2+1) by omega)
  rw [hmass]
  apply (sq_le_sq₀ (mul_nonneg (root_pos _).le (by positivity)) (by positivity)).mp
  rw [mul_pow,root_sq,mul_pow (2:ℝ)]
  change (n:ℝ) * c^2 ≤ 2^2 * _
  linarith [mul_le_mul_of_nonneg_right hn (sq_nonneg c)]

end Witness
end
end

/-! ## Witness.Tails -/

/-! Simultaneous fourth-moment control at all nodes of the tree. -/
section
noncomputable section
namespace Witness
open Finset

def tailEvent {I : Type} [DecidableEq I] [Fintype I] (S : Finset I) (R : ℝ) :=
  univ.filter (fun x : I → Bit => R < |score S x|)

theorem markov4 {I : Type} [DecidableEq I] [Fintype I] (S : Finset I) {R : ℝ}
    (hR : 0 < R) :
    ((tailEvent S R).card : ℝ) * R^4 ≤ 3*(S.card : ℝ)^2 * mass I := by
  calc
    _ = ∑ _x ∈ tailEvent S R, R^4 := by simp
    _ ≤ ∑ x ∈ tailEvent S R, score S x ^ 4 := by
      apply sum_le_sum
      intro x hx
      have h := pow_le_pow_left₀ hR.le (mem_filter.mp hx).2.le 4
      rwa [← abs_pow,abs_of_nonneg (show 0 ≤ score S x ^ 4 by positivity)] at h
    _ ≤ ∑ x : I → Bit, score S x ^ 4 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [fourth]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by unfold mass; positivity)

def badLevel (h d : ℕ) (H : ℝ) : Finset (Word h) :=
  univ.biUnion fun i : Cell d => tailEvent (fibre h i) (H * root h * price d)

theorem level_identity {h d : ℕ} (hd : d ≤ h) (M : ℝ) :
    (width d : ℝ) * (3 * (width (h-d) : ℝ)^2 * M) =
      3 * (1/4 : ℝ)^d * M * (root h ^ 4 * price d ^ 4) := by
  have e : root h ^ 4 = ((width d : ℝ) * width (h-d))^2 := by
    rw [show 4 = 2*2 from rfl,pow_mul,root_sq,← Nat.cast_mul, ← width_add,
      Nat.add_sub_of_le hd]
  rw [e]
  conv_lhs => rw [← mul_one ((width d : ℝ) * (3 * (width (h-d) : ℝ)^2 * M)), ← level_ratio d]
  ring

theorem level_count {h d : ℕ} (hd : d ≤ h) {H : ℝ} (hh : 0 < H) :
    ((badLevel h d H).card : ℝ) * H^4 ≤ 3*(1/4 : ℝ)^d * mass (Cell h) := by
  let R := H * root h * price d
  have hr : 0 < R := mul_pos (mul_pos hh (root_pos _)) (price_pos _)
  have hs : 0 < root h ^ 4 * price d ^ 4 := by
    have := root_pos h
    have := price_pos d
    positivity
  apply le_of_mul_le_mul_right _ hs
  rw [← level_identity hd]
  have hcnt : (badLevel h d H).card ≤ ∑ i : Cell d, (tailEvent (fibre h i) R).card :=
    card_biUnion_le
  calc
    _ = ((badLevel h d H).card : ℝ) * R^4 := by unfold R; ring
    _ ≤ (↑(∑ i : Cell d, (tailEvent (fibre h i) R).card) : ℝ) * R^4 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
    _ = ∑ i : Cell d, ((tailEvent (fibre h i) R).card : ℝ) * R^4 := by
      rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ _ : Cell d, (3 * (width (h-d) : ℝ)^2 * mass (Cell h)) := by
      apply sum_le_sum
      intro i _
      refine (markov4 (fibre h i) hr).trans ?_
      have e : ((fibre h i).card : ℝ) ≤ width (h-d) := by exact_mod_cast fibre_size i hd
      unfold mass
      gcongr
    _ = _ := by simp [Cell]
end Witness
end
end

/-! ## Witness.AllCells -/

section
noncomputable section
namespace Witness
open Finset

def badTree (h : ℕ) (H : ℝ) := (range (h+1)).biUnion fun d => badLevel h d H

theorem geom_tree (n : ℕ) :
    (∑ d ∈ range n, (3*(1/4 : ℝ)^d)) = 4*(1-(1/4 : ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem tree_count (h : ℕ) {H : ℝ} (hH : 0 < H) :
    ((badTree h H).card : ℝ) * H^4 ≤ 4 * mass (Cell h) := by
  have c : (badTree h H).card ≤ ∑ d ∈ range (h+1), (badLevel h d H).card :=
    card_biUnion_le
  calc
    _ ≤ (↑(∑ d ∈ range (h+1), (badLevel h d H).card) : ℝ) * H^4 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
    _ = ∑ d ∈ range (h+1), ((badLevel h d H).card : ℝ) * H^4 := by rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ d ∈ range (h+1), 3*(1/4 : ℝ)^d * mass (Cell h) :=
      sum_le_sum fun d hd => level_count (Nat.le_of_lt_succ (mem_range.mp hd)) hH
    _ ≤ _ := by
      rw [← sum_mul,geom_tree]
      apply mul_le_mul_of_nonneg_right _ (by unfold mass; positivity)
      have : (0 : ℝ) ≤ (1/4 : ℝ)^(h+1) := by positivity
      linarith

def Balanced (H : ℝ) {h : ℕ} (x : Word h) : Prop :=
  ∀ d ≤ h, ∀ i : Cell d, |score (fibre h i) x| ≤ H * root h * price d

theorem balanced_of_good {h : ℕ} {H : ℝ} {x : Word h} (hx : x ∉ badTree h H) :
    Balanced H x := by
  intro d hd i
  by_contra! hh
  exact hx (mem_biUnion.mpr ⟨d,mem_range.mpr (Nat.lt_succ_of_le hd),
    mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩⟩)
end Witness
end
end

/-! ## Witness.SmallBall -/

section
noncomputable section
namespace Witness
open Finset Filter

def smallBall (h : ℕ) (R : ℝ) : Finset (Word h) :=
  univ.filter fun x => |score univ x| ≤ R

theorem small_card (h : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ((smallBall h R).card : ℝ) ≤ (R+1) * ((width h).choose (width h / 2) : ℝ) := by
  let S := smallBall h R
  let A := S.image (fun x => (zeros x).card)
  have hA : (A.card : ℝ) ≤ R+1 := by
    apply short_card (N := Fintype.card (Cell h)) hR
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [← total_sign]
    exact (mem_filter.mp hx).2
  have hle : S.card ≤ A.card * (width h).choose (width h / 2) := by
    let B := A.biUnion fun k => powersetCard k (univ : Finset (Cell h))
    have sub : S.card ≤ B.card := by
      apply card_le_card_of_injOn zeros _ zeros_injective.injOn
      intro x hx
      exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ hx,
        mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    refine sub.trans (card_biUnion_le.trans ?_)
    rw [← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_le_middle _ _
  have hc : (S.card : ℝ) ≤ (A.card : ℝ) * ((width h).choose (width h / 2) : ℝ) :=
    by exact_mod_cast hle
  exact hc.trans (mul_le_mul_of_nonneg_right hA (by positivity))

theorem small_count (h : ℕ) {a : ℝ} (ha : 0 < a) (hh : 1 ≤ a*root h) :
    ((smallBall h (a*root h)).card : ℝ) ≤ 4*a * mass (Cell h) := by
  have hr := root_pos h
  calc
    _ ≤ _ := small_card h (mul_pos ha hr).le
    _ ≤ (2*a * root h) * ((width h).choose (width h / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2*a * (root h * ((width h).choose (width h / 2) : ℝ)) := mul_assoc _ _ _
    _ ≤ _ := by
      have hh' := mul_le_mul_of_nonneg_left (middle_root h) (show (0:ℝ) ≤ 2*a by positivity)
      linarith

def sound (h : ℕ) (a H : ℝ) : Finset (Word h) :=
  univ \ (smallBall h (a*root h) ∪ badTree h H)

theorem sound_spec {h : ℕ} {a H : ℝ} {x : Word h} (hx : x ∈ sound h a H) :
    a*root h < |score univ x| ∧ Balanced H x := by
  obtain ⟨_,hh⟩ := mem_sdiff.mp hx
  refine ⟨lt_of_not_ge ?_,balanced_of_good fun e => hh (mem_union_right _ e)⟩
  exact fun e => hh (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩))
end Witness
end
end

/-! ## Witness.Leaf -/

/-! A one-level mask certificate and the graph with labeled vertices. -/
section
noncomputable section
namespace Witness
open Finset Filter

theorem leaf_ok {d : ℕ} (a : Word d) :
    gauge.ok (leaf a) (((univ.filter fun i => a i ≠ 0).card : ℝ) * price d) := by
  let b : Path := fun j i => if j = d then a (cell d i.val) else 0
  refine eventually_atTop.mpr ⟨d,?_⟩
  intro h hh
  have hd : d ∈ range (h+1) := mem_range.mpr (by omega)
  refine ⟨b,?_,?_⟩
  · intro i
    unfold traceAt
    rw [sum_eq_single_of_mem d hd]
    · simp [b,leaf]
    · intro j _ he
      simp [b,he]
  · unfold cost
    rw [sum_eq_single_of_mem d hd]
    · rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      apply le_of_eq
      apply sum_congr rfl
      intro i _
      by_cases hi : a i = 0 <;> simp [b,charge,hi]
    · intro j _ hj
      simp [b,hj,charge]

def snip (v : Mask) {d : ℕ} (a : Word d) : Mask :=
  leaf (fun i : Cell d => a i * v.val i.val)

theorem snip_ok {v : Mask} {d K : ℕ} {x y : Word d}
    (hv : AtLevel v.val d) (hxy : Katznelson.Hamming.arc 1 K x y) :
    gauge.ok (snip v y - snip v x - v) (↑K * price d) := by
  let a : Word d := fun i => (y i - x i - 1) * v.val i.val
  have e : snip v y - snip v x - v = leaf a := by
    apply Subtype.ext
    funext i
    change y (cell d i) * v.val (cell d i).val - x (cell d i) * v.val (cell d i).val -
      v.val i = (y (cell d i) - x (cell d i) - 1) * v.val (cell d i).val
    rw [hv]
    ring
  rw [e]
  apply gauge.mono (leaf_ok a)
  apply mul_le_mul_of_nonneg_right _ (price_pos _).le
  have le : (univ.filter fun i => a i ≠ 0).card ≤ K := by
    refine le_trans (card_le_card ?_) hxy
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hi).2
      (by simp [a,e])⟩
  exact_mod_cast le

theorem mask_sub_comm (x y : Mask) : x - y = y - x := by
  apply Subtype.ext
  funext i
  change x.val i - y.val i = y.val i - x.val i
  simp [sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm]
end Witness
end
end

/-! ## Witness.MaskGraph -/

/-! Use the finite binary collision theorem rather than Lovász's theorem. -/
section
noncomputable section
namespace Witness
open Finset Filter

theorem mask_graphs : Graphs gauge := by
  classical
  intro v δ hd C _ _
  let _ := Fintype.ofFinite C
  let K := Fintype.card C
  let r := 3*K
  obtain ⟨t,ht⟩ := v.property
  have hlim : Tendsto (fun n => (r : ℝ) * price n) atTop (nhds 0) := by
    simpa [price] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
        (show (1:ℝ)/2 < 1 by norm_num)).const_mul (r : ℝ)
  have hwidth : Tendsto width atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 64 by decide)
  obtain ⟨d,hv,hr,hs⟩ := ((eventually_ge_atTop t).and
    ((hwidth.eventually (eventually_gt_atTop r)).and
     (hlim.eventually (gt_mem_nhds hd)))).exists
  let m := Fintype.card (Word d)
  let e : Word d ≃ Fin m := Fintype.equivFin _
  let w := fun j : ℕ => if h : j < m then snip v (e.symm ⟨j,h⟩) else 0
  have hw (x : Word d) : w (e x).val = snip v x := by simp [w,(e x).isLt]
  refine ⟨m,w,?_⟩
  intro c
  let colors := fun x : Word d => Fintype.equivFin C (c (e x).val)
  have hK : 0 < K := Fintype.card_pos
  have hb : 3 * (K * (2 - 1)) / 2 ≤ r := by unfold r; omega
  obtain ⟨x,y,hxy,he⟩ := Katznelson.Hamming.collision hK hb (1 : ZMod 2) colors
  have hc := (Fintype.equivFin C).injective he
  have hne : (e x).val ≠ (e y).val := by
    intro eq
    obtain rfl := e.injective (Fin.ext eq)
    have ha : width d ≤ r := by simpa [Katznelson.Hamming.arc,Cell] using hxy
    exact Nat.not_le_of_lt hr ha
  have ho := gauge.mono (snip_ok (ht.mono hv) hxy) (le_of_lt hs)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_,_,h,(e y).isLt.le,hc,by rw [hw,hw]; exact ho⟩
  · exact ⟨_,_,h,(e x).isLt.le,hc.symm,by rw [hw,hw,mask_sub_comm (snip v x)]; exact ho⟩

theorem rich_masks : ∃ l : ℕ → Mask, Rich gauge l := by
  obtain ⟨l,hl⟩ := schedule (α := Mask)
  refine ⟨l,?_⟩
  intro v δ hd s
  obtain ⟨m,hm⟩ := exists_nat_subset_range s
  obtain ⟨i,hi,hv⟩ := hl v m
  refine ⟨i,fun h => (not_lt.mpr hi.le) (mem_range.mp (hm h)),?_⟩
  rw [hv,sub_self]
  exact gauge.mono gauge.zero hd.le
end Witness
end
end

/-! ## Witness.Telescope -/

/-! A telescoping majority estimate valid for every certificate of small cost. -/
section
noncomputable section
namespace Witness
open Finset

theorem trace_const (b : Path) (d j : ℕ) :
    traceAt b d (cell d j).val = traceAt b d j := by
  unfold traceAt
  apply sum_congr rfl
  intro i hi
  rw [cell_refine (mem_range.mp hi).le]

def twist {h : ℕ} (x : Word h) (b : Path) (n : ℕ) : ℝ :=
  ∑ j, sign (x j) * sign (traceAt b n j.val)

theorem twist_step {h : ℕ} (x : Word h) (b : Path) (d : ℕ) :
    twist x b (d+1) - twist x b d =
      ∑ i : Cell d, score (fibre h i) x *
        (sign (traceAt b d i.val) * (sign (b d i) - 1)) := by
  unfold twist
  rw [← sum_sub_distrib, ← sum_partition (d := d)]
  apply sum_congr rfl
  intro i _
  unfold score
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  have hj' := (mem_filter.mp hj).2
  have hc := trace_const b d j.val
  rw [hj'] at hc
  rw [show traceAt b (d+1) j.val = traceAt b d j.val + b d (cell d j.val) from sum_range_succ _ _,
    sign_add,hj',hc]
  ring

theorem twist_diff {h : ℕ} {H : ℝ} {x : Word h} (hx : Balanced H x) (b : Path)
    (d : ℕ) (hd : d ≤ h) :
    |twist x b (d+1) - twist x b d| ≤
        2 * H * root h * ∑ i : Cell d, charge (b d i) d := by
  rw [twist_step,mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_mul,abs_sign,one_mul]
  rcases bit_cases (b d i) with e|e
  · simp [charge,e]
  · rw [e,sign_one,show |(-1:ℝ)-1| = 2 by norm_num,show charge 1 d = price d by simp [charge]]
    linarith [hx d hd i]

theorem twist_bound {h : ℕ} {H : ℝ} {x : Word h} (hx : Balanced H x) (b : Path)
    {n : ℕ} (hn : n ≤ h+1) :
    |twist x b n - score univ x| ≤ 2 * H * root h * cost b n := by
  induction n with
  | zero => simp [twist,traceAt,score,cost]
  | succ n ih =>
    have ht := (abs_sub_le (twist x b (n+1)) (twist x b n) (score univ x)).trans
      (add_le_add (twist_diff hx b n (by omega)) (ih (by omega)))
    unfold cost at *
    rw [sum_range_succ,mul_add,add_comm (2 * H * root h * _)]
    exact ht

def majorityBit {h : ℕ} (x : Word h) : Bit := if score univ x ≥ 0 then 0 else 1

theorem score_flip {h : ℕ} {a : ℝ} (ha : 0 < a) {x y : Word h}
    (hx : a*root h < |score univ x|)
    (he : |score univ x + score univ y| ≤ a*root h) :
    majorityBit y = majorityBit x + 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have := mul_pos ha (root_pos h)
  unfold majorityBit
  by_cases hz : score univ x ≥ 0
  · rw [abs_of_nonneg hz] at hx
    rw [ite_eq_left hz,ite_eq_right (show ¬ score univ y ≥ 0 by linarith),zero_add]
  · rw [abs_of_neg (by linarith)] at hx
    rw [ite_eq_right hz,ite_eq_left (show score univ y ≥ 0 by linarith)]
    decide

theorem certified_flip {h : ℕ} {a H : ℝ} (ha : 0 < a) (hH : 0 < H)
    {x y : Word h} (hx : x ∈ sound h a H)
    (b : Path) (hc : cost b (h+1) ≤ a/(2*H))
    (he : ∀ j : Cell h, y j = x j + traceAt b (h+1) j.val + 1) :
    majorityBit y = majorityBit x + 1 := by
  obtain ⟨hl,hb⟩ := sound_spec hx
  have hy : score univ y = -twist x b (h+1) := by
    unfold score twist
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    simp [he,sign_add]
  refine score_flip ha hl ?_
  rw [hy, ← sub_eq_add_neg,abs_sub_comm]
  apply (twist_bound hb b le_rfl).trans
  have hh := (le_div_iff₀ (by positivity : 0 < 2*H)).mp hc
  have hg := mul_le_mul_of_nonneg_right hh (root_pos h).le
  linarith
end Witness
end
end

/-! ## Witness.Majority -/

/-! One choice of thresholds works at all sufficiently large depths. -/
section
noncomputable section
namespace Witness
open Finset Filter

theorem sound_count {ε a H : ℝ} {h : ℕ} (he : 0 < ε) (ha : 0 < a) (hA : 4*a ≤ ε/4)
    (hH : 0 < H) (hhuge : 4 ≤ ε/4 * H^4) (hh : 1 ≤ a*root h) :
    (1-ε) * mass (Cell h) < ((sound h a H).card : ℝ) := by
  have hm : 0 < mass (Cell h) := by unfold mass; positivity
  have h₁ : ((smallBall h (a*root h)).card : ℝ) ≤ ε/4 * mass (Cell h) :=
    (small_count h ha hh).trans (mul_le_mul_of_nonneg_right hA hm.le)
  have h₂ : ((badTree h H).card : ℝ) ≤ ε/4 * mass (Cell h) := by
    apply le_of_mul_le_mul_right _ (show 0 < H^4 by positivity)
    refine (tree_count h hH).trans ?_
    rw [mul_right_comm (ε/4)]
    exact mul_le_mul_of_nonneg_right hhuge hm.le
  let A := smallBall h (a*root h)
  let B := badTree h H
  have hn : (sound h a H).card + (A ∪ B).card = Fintype.card (Word h) := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  have hu : (A ∪ B).card ≤ A.card + B.card := card_union_le _ _
  have hc : mass (Cell h) ≤ ((sound h a H).card : ℝ) + (A.card : ℝ) + B.card := by
    have hle : Fintype.card (Word h) ≤ (sound h a H).card + A.card + B.card := by omega
    exact_mod_cast hle
  change (A.card : ℝ) ≤ _ at h₁
  change (B.card : ℝ) ≤ _ at h₂
  linarith [mul_pos he hm]

theorem majority {ε : ℝ} (he : 0 < ε) :
    ∃ a H : ℝ, 0 < a ∧ 0 < H ∧ ∀ᶠ h in atTop,
      (1-ε) * mass (Cell h) < ((sound h a H).card : ℝ) := by
  let a := ε/16
  have ha : 0 < a := by unfold a; positivity
  let H := max 1 (16/ε)
  have hH : 1 ≤ H := le_max_left _ _
  have hH' : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hbig : 4 ≤ ε/4 * H^4 := by
    have h₁ : 16 / ε ≤ H := le_max_right _ _
    have h₂ := (div_le_iff₀ he).mp h₁
    have h₃ : H ≤ H^4 := by simpa using pow_le_pow_right₀ hH (show 1 ≤ (4:ℕ) by decide)
    linarith [mul_le_mul_of_nonneg_left h₃ he.le]
  refine ⟨a,H,ha,hH',?_⟩
  filter_upwards [root_large (a := 1/a)] with h hh
  apply sound_count he ha (by unfold a; linarith) hH' hbig
  rw [mul_comm]
  exact ((div_lt_iff₀ ha).mp hh).le
end Witness
end
end

/-! ## Witness.Cube -/

/-! The large subset of the cube is chosen once, not separately for each shift. -/
section
noncomputable section
namespace Witness
open Filter Finset

def Retained (l : ℕ → Mask) (δ : ℝ) (N : ℕ) : Set Block :=
  {E | E ⊆ range N ∧ RightBlock gauge l ∅ full δ E}
theorem retained_finite (l : ℕ → Mask) (δ : ℝ) (N : ℕ) : (Retained l δ N).Finite :=
  (finite_toSet (range N).powerset).subset fun _ h => mem_powerset.mpr h.1

theorem cube (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (l : ℕ → Mask) (N : ℕ),
    ∃ (h : ℕ) (G : Finset (Word h)), (1-ε) * mass (Cell h) < (G.card : ℝ) ∧
      ∀ E ∈ Retained l δ N, ∀ x ∈ G, ∀ y : Word h,
        (∀ j, y j = x j + (lab l E).val j.val) → majorityBit y = majorityBit x + 1 := by
  obtain ⟨a,H,ha,hH,hlarge⟩ := majority he
  let δ := a/(2*H)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro l N
  have ev : ∀ᶠ h : ℕ in atTop, ∀ E ∈ Retained l δ N,
      ∃ b : Path, (∀ i, (lab l E - full).val i = traceAt b (h+1) i) ∧ cost b (h+1) ≤ δ :=
    (eventually_all_finite (retained_finite l δ N)).mpr fun _ h => h.2.2.2
  obtain ⟨h,hg,hb⟩ := (hlarge.and ev).exists
  refine ⟨h,sound h a H,hg,?_⟩
  intro E hE x hx y hy
  obtain ⟨b,ht,hc⟩ := hb E hE
  apply certified_flip ha hH hx b hc
  intro j
  rw [hy,← ht]
  change x j + (lab l E).val j.val = x j + ((lab l E).val j.val - 1) + 1
  abel
end Witness
end
end

/-! ## Witness.Radix -/

section
noncomputable section
namespace Witness
open Filter

def base (A N : ℕ) := 2*A + 3*N

theorem large_base {h : ℕ} (N : ℕ) {ε : ℝ} {G : Finset (Word h)}
    (hg : (1-ε)*mass (Cell h) < (G.card : ℝ)) :
    ∃ A : ℕ, 0 < A ∧ (1-ε) * ((base A N : ℝ)^width h) < (G.card : ℝ) * (A:ℝ)^width h := by
  let n := width h
  have hlim : Tendsto (fun A : ℕ => (1-ε)*(2+(3*N:ℝ)/A)^n)
      atTop (nhds ((1-ε)*(2:ℝ)^n)) := by
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).add
        (tendsto_natCast_atTop_atTop.const_div_atTop (3*N : ℝ))).pow n
      |>.const_mul (1-ε)
  have hG : (1-ε)*(2:ℝ)^n < G.card := by simpa [n,mass,Cell,Bit,ZMod.card] using hg
  obtain ⟨A,hA,h⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually (gt_mem_nhds hG))).exists
  have ha : 0 < (A:ℝ) := by positivity
  refine ⟨A,hA,?_⟩
  have hx := mul_lt_mul_of_pos_right h (pow_pos ha n)
  rw [mul_assoc,← mul_pow,add_mul,div_mul_cancel₀ _ ha.ne'] at hx
  simpa [base,n] using hx
end Witness
end
end

/-! ## Witness.Digits -/

/-! Natural-number coding of bounded digit strings. -/
section
namespace Witness
open Finset
variable {m B : ℕ}

def pack (B : ℕ) (u : Fin m → ℕ) : ℕ := ∑ i, u i * B^i.val

theorem pack_succ (u : Fin (m+1) → ℕ) :
    pack B u = u 0 + B * pack B (fun i : Fin m => u i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fin.val_succ,pow_succ]
  ring

theorem pack_bound {u : Fin m → ℕ} (h : ∀ i, u i < B) : pack B u < B^m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have hx := ih (u := fun i => u i.succ) (fun i => h i.succ)
    rw [pack_succ,pow_succ']
    have hh := Nat.mul_le_mul_left B hx
    rw [Nat.mul_succ] at hh
    have := h 0
    omega

theorem pack_pos {u : Fin m → ℕ} (h : ∀ i, 0 < u i) (hm : 0 < m) (hb : 0 < B) :
    0 < pack B u := by
  let _ : NeZero m := ⟨hm.ne'⟩
  exact sum_pos (fun i _ => Nat.mul_pos (h i) (pow_pos hb _)) univ_nonempty

theorem pack_injective {u v : Fin m → ℕ} (hu : ∀ i, u i < B) (hv : ∀ i, v i < B)
    (e : pack B u = pack B v) : u = v := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    rw [pack_succ,pack_succ] at e
    have h₀ : u 0 = v 0 := by
      have hm := congrArg (· % B) e
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hu 0),
        Nat.mod_eq_of_lt (hv 0)] using hm
    rw [h₀] at e
    have hB := lt_of_le_of_lt (Nat.zero_le _) (hu 0)
    have tail := ih (fun i => hu i.succ) (fun i => hv i.succ)
      (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel e))
    funext i
    exact Fin.cases h₀ (fun j => congrFun tail j) i

theorem pack_add (u v : Fin m → ℕ) : pack B (u+v) = pack B u + pack B v := by
  simp only [pack,Pi.add_apply,add_mul,sum_add_distrib]

theorem pack_sum (u : ℕ → Fin m → ℕ) (E : Block) :
    pack B (fun j => ∑ i ∈ E, u i j) = ∑ i ∈ E, pack B (u i) := by
  simp only [pack,sum_mul]
  exact sum_comm

noncomputable def bits (B m : ℕ) (n : ℕ) : Fin m → Bit :=
  if h : 0 < B then
    let _ : Nonempty {u : Fin m → ℕ // ∀ i, u i < B} := ⟨⟨fun _ => 0,fun _ => h⟩⟩
    let z := Function.invFun (fun u : {u : Fin m → ℕ // ∀ i, u i < B} => pack B u.val) n
    fun i => z.val i
  else 0

theorem bits_pack {u : Fin m → ℕ} (hb : 0 < B) (h : ∀ i, u i < B) :
    bits B m (pack B u) = fun i => (u i : Bit) := by
  let X := {v : Fin m → ℕ // ∀ i, v i < B}
  let f : X → ℕ := fun v => pack B v.val
  let _ : Nonempty X := ⟨⟨u,h⟩⟩
  have hi : Function.Injective f :=
    fun v w eq => Subtype.ext (pack_injective v.property w.property eq)
  unfold bits
  rw [dite_eq_left hb]
  change (fun i => ((Function.invFun f (f ⟨u,h⟩)).val i : Bit)) = _
  rw [Function.leftInverse_invFun hi]
end Witness
end

/-! ## Witness.NoCarry -/

/-! Entry digits 2t+x and summand digits 2+e. The extra 2 makes all
summands positive without changing any parity. -/
section
noncomputable section
namespace Witness
open Finset
variable {h A N : ℕ} {l : ℕ → Mask} {E : Block}

abbrev Copies (h A : ℕ) := Cell h → Fin A

def start (x : Word h) (t : Copies h A) (j : Cell h) := 2*(t j).val + (x j).val
def digit (l : ℕ → Mask) (i : ℕ) (j : Cell h) : ℕ := 2 + ((l i).val j.val).val
def maskAdvance (h : ℕ) (l : ℕ → Mask) (E : Block) (j : Cell h) := ∑ i ∈ E, digit l i j

theorem base_ge (ha : 0 < A) (N : ℕ) : 2 ≤ base A N := by unfold base; omega

theorem start_less (x : Word h) (t : Copies h A) (j : Cell h) :
    start x t j < 2*A := by
  have h₁ := (t j).isLt
  have h₂ := (x j).val_lt
  unfold start
  omega

theorem maskAdvance_le (h : ℕ) (l : ℕ → Mask) (hs : E ⊆ range N) (j : Cell h) :
    maskAdvance h l E j ≤ 3*N := by
  have hc : E.card ≤ N := (card_le_card hs).trans_eq (card_range _)
  calc
    _ ≤ ∑ _i ∈ E, 3 := by
      apply sum_le_sum
      intro i _
      have hh := ((l i).val j.val).val_lt
      unfold digit
      omega
    _ = E.card * 3 := by simp
    _ ≤ _ := by omega

theorem no_carry (x : Word h) (t : Copies h A) (hs : E ⊆ range N) (l : ℕ → Mask)
    (j : Cell h) : (start x t + maskAdvance h l E) j < base A N :=
  Nat.add_lt_add_of_lt_of_le (start_less x t j) (maskAdvance_le h l hs j)

theorem start_bits (x : Word h) (t : Copies h A) (j : Cell h) :
    (start x t j : Bit) = x j := by
  have h₂ : (2 : Bit) = 0 := by decide
  simp [start,h₂]

theorem maskAdvance_bits (h : ℕ) (l : ℕ → Mask) (E : Block) (j : Cell h) :
    (maskAdvance h l E j : Bit) = (lab l E).val j.val := by
  have h₂ : (2 : Bit) = 0 := by decide
  simp [maskAdvance,digit,h₂,lab,Finset.sum_apply]

def entry (N : ℕ) (x : Word h × Copies h A) := pack (base A N) (start x.1 x.2)

theorem entry_injective (N : ℕ) : Function.Injective (entry (h := h) (A := A) N) := by
  rintro ⟨x,t⟩ ⟨y,u⟩ eq
  have h₁ : start x t = start y u :=
    pack_injective (B := base A N) (fun j => (start_less x t j).trans_le (Nat.le_add_right _ _))
      (fun j => (start_less y u j).trans_le (Nat.le_add_right _ _)) eq
  have ex : x = y := by
    funext j
    rw [← start_bits x t j,h₁,start_bits]
  subst y
  congr 1
  funext j
  have he := congrFun h₁ j
  unfold start at he
  exact Fin.ext (by omega)

end Witness
end
end

/-! ## Witness.Tile -/

/-! From binary words to a one-dimensional tile. -/
section
noncomputable section
namespace Witness
open Finset

variable {h A N : ℕ} {l : ℕ → Mask} {E : Block}

def moveBy (A N h : ℕ) (l : ℕ → Mask) (E : Block) :=
  pack (base A N) (maskAdvance h l E)
def steps (A N h : ℕ) (l : ℕ → Mask) (δ : ℝ) : Set ℕ :=
  moveBy A N h l '' Retained l δ N

theorem move_pos (h : ℕ) (l : ℕ → Mask) (ha : 0 < A) (he : E.Nonempty) :
    0 < moveBy A N h l E := by
  refine pack_pos ?_ (width_pos _) (lt_of_lt_of_le (by decide : 0 < 2) (base_ge ha N))
  intro j
  exact sum_pos (fun i _ => by unfold digit; omega) he

theorem move_lt (h : ℕ) (l : ℕ → Mask) (ha : 0 < A) (hs : E ⊆ range N) :
    moveBy A N h l E < (base A N)^width h := by
  apply pack_bound
  intro j
  have hle := maskAdvance_le h l hs j
  unfold base
  omega

def bitAt (h A N n : ℕ) : Bit := majorityBit (h := h) (bits (base A N) (width h) n)

def Works (l : ℕ → Mask) (δ : ℝ) (N : ℕ) (G : Finset (Word h)) : Prop :=
  ∀ E ∈ Retained l δ N, ∀ x ∈ G, ∀ y : Word h,
    (∀ j, y j = x j + (lab l E).val j.val) → majorityBit y = majorityBit x + 1

theorem change_bit {δ : ℝ} {G : Finset (Word h)} (ha : 0 < A) (hw : Works l δ N G)
    {x : Word h} (hx : x ∈ G) (t : Copies h A) (he : E ∈ Retained l δ N) :
    bitAt h A N (entry N (x,t) + moveBy A N h l E) = bitAt h A N (entry N (x,t)) + 1 := by
  have hb : 0 < base A N := lt_of_lt_of_le (by decide : 0 < 2) (base_ge ha N)
  have hx' : ∀ i, start x t i < base A N :=
    fun i => (start_less x t i).trans_le (Nat.le_add_right _ _)
  change bitAt h A N (pack (base A N) (start x t) + pack (base A N) (maskAdvance h l E)) =
    bitAt h A N (pack (base A N) (start x t)) + 1
  unfold bitAt
  rw [← pack_add,bits_pack hb (no_carry x t he.1 l),bits_pack hb hx']
  simp only [Pi.add_apply,Nat.cast_add,start_bits,maskAdvance_bits]
  exact hw _ he _ hx _ (fun _ => rfl)

def tile {δ : ℝ} {G : Finset (Word h)} (ha : 0 < A) (hw : Works l δ N G) : Tile where
  len := (base A N)^width h
  bound := (base_ge ha N).trans (by simpa using Nat.pow_le_pow_right (show 0 < base A N from lt_of_lt_of_le (by decide : 0 < 2) (base_ge ha N)) (show 1 ≤ width h from width_pos _))
  moves := steps A N h l δ
  small := by
    rintro _ ⟨E,he,rfl⟩
    exact ⟨move_pos _ _ ha he.2.1,move_lt _ _ ha he.1⟩
  bit := bitAt h A N
  good := (G ×ˢ (univ : Finset (Copies h A))).image (entry N)
  inside := by
    intro n hn
    obtain ⟨⟨x,t⟩,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (pack_bound (B := base A N) fun i =>
      (start_less x t i).trans_le (Nat.le_add_right _ _))
  flip := by
    intro n hn
    obtain ⟨⟨x,t⟩,hx,rfl⟩ := mem_image.mp hn
    rintro _ ⟨E,he,rfl⟩
    refine ⟨?_,change_bit ha hw (mem_product.mp hx).1 t he⟩
    change pack (base A N) (start x t) + pack (base A N) (maskAdvance h l E) < _
    rw [← pack_add]
    exact pack_bound (no_carry x t he.1 l)

theorem tile_count {δ : ℝ} {G : Finset (Word h)} (ha : 0 < A) (hw : Works l δ N G) :
    (tile ha hw).good.card = G.card * A^width h := by
  change ((G ×ˢ (univ : Finset (Copies h A))).image (entry N)).card = _
  rw [card_image_of_injOn (entry_injective _).injOn,card_product,card_univ]
  simp [Copies,Cell]
end Witness
end
end

/-! ## Witness.Positive -/

/-! The complete finite block theorem and the positive part of Theorem A. -/
section
noncomputable section
namespace Witness
open Finset Filter

theorem finite_tiles : HasTiles := by
  rintro ⟨k,u,r,m⟩ ε he
  obtain ⟨δ,hd,hh⟩ := cube ε he
  obtain ⟨l,hl⟩ := rich_masks
  obtain ⟨N,hN⟩ := finite_bound mask_graphs hl full hd
    (show 0 < 1/(m+1 : ℝ) by positivity) u r
  obtain ⟨h,G,hg,hw⟩ := hh l N
  obtain ⟨A,ha,hb⟩ := large_base N hg
  have hw' : Works l δ N G := hw
  refine ⟨tile ha hw',?_,?_⟩
  · unfold Accurate
    rw [tile_count]
    change (1-ε) * (↑((base A N)^width h) : ℝ) < _
    simpa only [Nat.cast_mul,Nat.cast_pow] using hb
  · intro P f hf c
    let a := fun i => ((P * pack (base A N) (digit l i : Cell h → ℕ) : ℕ) : ℤ)
    obtain ⟨E,hs,hr,y,hy⟩ := hN a f hf c
    have hh : total a E = ((P * moveBy A N h l E : ℕ) : ℤ) := by
      have heq : moveBy A N h l E = ∑ i ∈ E, pack (base A N) (digit l i : Cell h → ℕ) :=
        pack_sum (fun i => (digit l i : Cell h → ℕ)) E
      rw [heq,mul_sum,Nat.cast_sum]
      rfl
    rw [hh] at hy
    exact ⟨_,⟨E,⟨hs,hr⟩,rfl⟩,move_pos _ _ ha hr.1,y,hy⟩

/-- All four constructions may prescribe their dilations *after* seeing every tile. -/
theorem positive (ε : ℕ → ℝ) (he : ∀ j, 0 < ε j) :
    ∃ T : ℕ → Tile, (∀ j, Accurate (T j) (ε j)) ∧
      ∀ P : ℕ → ℕ, (∀ j, 0 < P j) → Tendsto P atTop atTop → Recurring (along T P) :=
  assemble finite_tiles ε he
end Witness
end
end

/-! ## Witness.Rank -/

/-! A nontrivial limiting involution rules out discrete spectrum. -/
section
noncomputable section
namespace Witness
open Filter MeasureTheory MeasurableSpace Set
variable {X : Type*} [m : MeasurableSpace X] {T : Dyn X} {J : X → X} {S : Set ℕ}

theorem eigen_of_ae {f : X → ℂ} (hf : MemLp f 2 T.measure) {z : ℂ} (hz : ‖z‖ = 1)
    (he : ∀ᵐ x ∂T.measure, f (T.act step x) = z * f x) :
    Eigen T.koopmanRep (hf.toLp f) := by
  refine ⟨z,hz,?_⟩
  apply Lp.ext
  filter_upwards [koop_ae T step (hf.toLp f),
    (T.preserves step).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp,he,
    Lp.coeFn_smul z (hf.toLp f),hf.coeFn_toLp] with x h1 h2 h3 h4 h5
  exact (h1.trans h2).trans (h3.trans ((congrArg (z * ·) h5.symm).trans h4.symm))

theorem StrongFlip.trivial_on_discrete {hm : MeasurePreserving J T.measure T.measure}
    {hi : Function.Involutive J}
    (h : StrongFlip T.koopmanRep (pull hm hi) S) (hr : ColorReturns S)
    (hd : DiscreteSpectrum T) {A : Set X} (ha : MeasurableSet A) :
    ∀ᵐ x ∂T.measure, J x ∈ A ↔ x ∈ A := by
  have hs : @MeasurableSet X (generateFrom (characterSets T)) A := by
    rw [← show m = _ from hd]
    exact ha

  refine generateFrom_induction (characterSets T)
    (fun B _ => ∀ᵐ x ∂T.measure, J x ∈ B ↔ x ∈ B) ?_ ?_ ?_ ?_ A hs
  · rintro _ ⟨f,z,hf,h1,hz,he,B,_,rfl⟩ _
    have hf₂ : MemLp f 2 T.measure := MemLp.of_bound hf.aestronglyMeasurable 1
      (.of_forall fun x => (h1 x).le)
    have hfix := h.fixed hr (eigen_of_ae hf₂ hz he)
    have hJ := pull_ae hm hi (hf₂.toLp f)
    rw [hfix] at hJ
    have e : f ∘ J =ᵐ[T.measure] f :=
      (hm.quasiMeasurePreserving.ae_eq_comp hf₂.coeFn_toLp).symm.trans
        (hJ.symm.trans hf₂.coeFn_toLp)
    filter_upwards [e] with x hx
    change (f ∘ J) x ∈ B ↔ f x ∈ B
    rw [hx]
  · exact .of_forall fun _ => Iff.rfl
  · exact fun _ _ ht => ht.mono fun _ e => not_congr e
  · intro t _ ht
    filter_upwards [ae_all_iff.mpr ht] with x hx
    simp only [mem_iUnion,hx]

theorem StrongFlip.not_discrete {hm : MeasurePreserving J T.measure T.measure}
    {hi : Function.Involutive J}
    (h : StrongFlip T.koopmanRep (pull hm hi) S) (hr : ColorReturns S)
    {A : Set X} (ha : MeasurableSet A) (hJ : ∀ x, J x ∈ A ↔ x ∉ A) :
    ¬ DiscreteSpectrum T := by
  intro hd
  obtain ⟨x,hx⟩ := (h.trivial_on_discrete hr hd ha).exists
  have e := hJ x
  tauto
end Witness
end
end

/-! ## Witness.Odometer -/

/-! The prescribed odometer part, with the same parameterized set
of generalized-polynomial return times. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X]

/-- The limiting involution is a commuting transformation, and
rigidity holds along the doubles of the *same* S. -/
structure FlipLimit (T : Dyn X) (J : X → X) (S : Set ℕ) : Prop where
  preserves : MeasurePreserving J T.measure T.measure
  twice : Function.Involutive J
  commutes : Function.Commute (T.act step) J
  strong : StrongFlip T.koopmanRep (pull preserves twice) S
  rigid : RigidDoubles T.koopmanRep S

/-- The rank two assertion is recorded by its two constituents:
a compact (two-point) skew product over a discrete-spectrum system,
and the failure of discrete spectrum of that skew product. -/
def OdometerWitness (C : Clock X) (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ (c : X → ZMod 2) (hc : Measurable c),
    let T := skew coin C.R hc
    Ergodic (T.act step) T.measure ∧
    Kronecker T C.R Prod.fst ∧ ¬ DiscreteSpectrum T ∧
    FlipLimit T swap S ∧ ∃ A, Avoids T S η A

theorem Placed.odometer {C : Clock X} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}
    (h : Placed C T ε η) (hr : Recurring (along T C.P)) :
    OdometerWitness C (along T C.P) η := by
  refine ⟨C.chi T,C.chi_meas T,h.ergodic hr,h.kronecker hr,?_,
    ⟨swap_measure C.R.measure,swap_twice,skew_swap _ _,h.strong,h.rigid⟩,h.avoids⟩
  have hm : MeasurePreserving swap (C.Q T).measure (C.Q T).measure := swap_measure C.R.measure
  have ht : StrongFlip (C.Q T).koopmanRep (pull hm swap_twice) (along T C.P) := h.strong
  refine ht.not_discrete hr.colors
    ((measurableSet_singleton (0 : ZMod 2)).preimage measurable_snd) ?_
  exact fun p => (show ∀ a : ZMod 2, 1+a=0 ↔ a ≠ 0 by decide) p.2

/-- A(1) and A(2a) together, without assumptions on the available periods. -/
theorem first_witness (C : Clock X) {η : ℝ} (hη : 0 < η) :
    ∃ S : Set ℕ, Recurring S ∧ OdometerWitness C S η := by
  obtain ⟨ε,he⟩ := budget_exists hη
  obtain ⟨T,ht,hT⟩ := positive ε he.positive
  obtain ⟨u,hu,h,_,_⟩ := C.placement he ht 1 (fun _ _ => 1)
  let D := C.select u hu
  have hr := hT D.P D.positive D.grows
  exact ⟨_,hr,h.odometer hr⟩

end Witness
end
end

/-! ## Witness.TorusFlip -/

/-! Strong rigidity on the analytic witness. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

variable {η : ℝ}
theorem flip (he : Budget e (η/100)) (hu : η < 1/2)
    (ha : ∀ j, Accurate (T j) (e j)) (hp : ∀ j, 0 < P j) :
    FlipLimit (rotor a b (D.skewFunction he.sum)) H (along T P) := by
  let Q := rotor a b (D.skewFunction he.sum)
  have hμ : Q.measure = area := rfl
  have hw : Q.measure.WeaklyRegular := by rw [hμ]; infer_instance
  have hh : MeasurePreserving H Q.measure Q.measure := H_preserves
  have h : StrongFlip Q.koopmanRep (pull hh H_twice) (along T P) := by
    refine strong_of_ae (T := Q) hh H_twice ?_
    have h1 : ∀ j, e j < 1 := fun j =>
      ((he.sum.le_tsum j (fun i _ => (he.positive i).le)).trans_lt he.total).trans (by linarith)
    have h2 := (D.E_good ha he h1).2
    have hm : MeasurePreserving Prod.fst Q.measure m := measurePreserving_fst (ν := m)
    filter_upwards [hm.quasiMeasurePreserving.ae h2] with p hx
    exact D.H_pointwise he.sum hp hx
  exact ⟨hh,H_twice,H_commutes _ _ _,h,h.doubles (pull_involutive _ _)⟩
end Score
end Witness.Torus
end
end

/-! ## Witness.Theta -/

/-! The doubled transfer series converges in the circle almost everywhere. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

def doubleTerm (j : ℕ) (x : C1) := (2:ℕ) • wrap ((W j).w.atom (D.q j) x)
def theta (x : C1) := ∑' j, D.doubleTerm j x

theorem theta_meas : Measurable D.theta := by
  refine Measurable.tsum fun j => ?_
  exact (show Continuous (D.doubleTerm j) by unfold doubleTerm; fun_prop).measurable

theorem double_summable {r : ℝ} (he : Budget e r)
    (ha : ∀ i, Accurate (T i) (e i)) (hu : ∀ i, e i < 1) :
    ∀ᵐ x ∂m, Summable (fun j => D.doubleTerm j x) := by
  filter_upwards [(D.E_good ha he hu).2] with x hx
  apply Summable.of_norm_bounded_eventually (he.sum.mul_left 2)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hx] with j hj
  exact ((W j).doubles (D.q j • x) hj).le

theorem theta_step {r : ℝ} (he : Budget e r)
    (ha : ∀ i, Accurate (T i) (e i)) (hu : ∀ i, e i < 1) :
    ∀ᵐ x ∂m, D.theta (x+a) - D.theta x = (2:ℕ) • wrap (D.phi x) := by
  have hh := D.double_summable he ha hu
  filter_upwards [hh,(measurePreserving_add_right m a).quasiMeasurePreserving.ae hh] with x hx hy
  have ht := (((D.summable he.sum x).hasSum.map wrap continuous_wrap).nsmul 2).tsum_eq
  unfold theta phi
  rw [← hy.tsum_sub hx,← ht]
  apply tsum_congr
  intro i
  dsimp only [Function.comp_apply,doubleTerm,term]
  rw [map_sub,smul_sub]
end Score
end Witness.Torus
end
end

/-! ## Witness.Quotient -/

/-! Identification of the two-point quotient with the torus rotation. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {θ : C1 → C1}

theorem quotient_measure (h : Measurable θ) :
    MeasurePreserving (quotient θ) area area := by
  have v (x : C1) : MeasurePreserving (fun y : C1 => (2:ℕ) • y - θ x) m m := by
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_right m (-θ x)).comp (circle_scaling (by decide : 0 < 2))
  exact (MeasurePreserving.id m).skew_product
    (g := fun x y => (2:ℕ) • y - θ x) (by unfold Function.uncurry; fun_prop)
    (.of_forall fun x => (v x).map_eq)

theorem H_free (p : Square) : H p ≠ p := by
  intro h
  have hh : half = 0 := add_left_cancel
    (show p.2+half = p.2+0 from (congrArg Prod.snd h).trans (add_zero _).symm)
  have hp := half_norm
  rw [hh,norm_zero] at hp
  norm_num at hp

theorem sheet (h : Measurable θ) :
    ∃ A : Set Square, MeasurableSet A ∧ ∀ p, H p ∈ A ↔ p ∉ A := by
  refine ⟨{p | p = choosePoint θ (quotient θ p)},
    measurableSet_eq_fun measurable_id ((choosePoint_meas h).comp (quotient_meas h)),?_⟩
  intro p
  simp only [mem_ofPred_eq,quotient_half]
  constructor
  · exact fun he he' => H_free p (he.trans he'.symm)
  · intro he
    exact (congrArg H ((preimages θ p).resolve_left he)).trans (H_twice _)

theorem H_factors (θ : C1 → C1) {f : Square → ℂ}
    (hf : f ∘ H =ᵐ[area] f) : f =ᵐ[area] (f ∘ choosePoint θ) ∘ quotient θ := by
  filter_upwards [hf] with p hp
  dsimp only [Function.comp_apply] at *
  rcases preimages θ p with h|h
  · exact congrArg f h
  · exact hp.symm.trans (congrArg f ((congrArg H h).trans (H_twice _)))

def bottom (a b : C1) := rotation area (a,(2:ℕ) • b)

theorem intertwine {a b : C1} {g : C(C1,ℝ)}
    (he : ∀ᵐ x ∂m, θ (x+a) - θ x = (2:ℕ) • wrap (g x)) {μ : Measure Square}
    (hp : MeasurePreserving Prod.fst μ m) :
    ∀ᵐ p ∂μ, quotient θ ((rotor a b g).act step p) = (bottom a b).act step (quotient θ p) := by
  filter_upwards [hp.quasiMeasurePreserving.ae he] with p hh
  rw [bottom,rotate,rotor_step]
  apply Prod.ext
  · exact add_comm _ _
  · simp only [quotient,Prod.snd_add,smul_add]
    rw [← hh]
    abel
end Witness.Torus
end
end

/-! ## Witness.DenseRotations -/

/-! Unique invariant measure on the base and on the double quotient. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {a b : C1} {P : ℕ → ℕ}

theorem first_dense (h : HitsBoxes P a b) : DenseRange fun n : ℕ => n • a := by
  apply Metric.denseRange_iff.mpr
  intro x r hr
  obtain ⟨k,_,hk,_⟩ := h 0 x 0 r hr
  exact ⟨P k,(dist_comm _ _).trans_lt hk⟩

theorem pair_dense (h : HitsBoxes P a b) :
    DenseRange fun n : ℕ => n • (a, (2:ℕ) • b) := by
  apply Metric.denseRange_iff.mpr
  intro x r hr
  obtain ⟨k,_,hk,hk'⟩ := h 0 x.1 (halve x.2) _ (half_pos hr)
  refine ⟨P k,?_⟩
  rw [dist_comm,Prod.dist_eq,max_lt_iff]
  refine ⟨hk.trans (half_lt_self hr),?_⟩
  change dist (P k • ((2:ℕ) • b)) x.2 < r
  rw [smul_comm]
  have hh := scaled_dist 2 (P k • b) (halve x.2)
  rw [halve_double,Nat.cast_ofNat] at hh
  linarith

theorem bottom_unique (h : HitsBoxes P a b) : UniqueLaw (bottom a b) :=
  unique_rotation area (pair_dense h)

theorem first_unique (h : HitsBoxes P a b) : UniqueLaw (rotation m a) :=
  unique_rotation m (first_dense h)

end Witness.Torus
end
end

/-! ## Witness.Absolute -/

/-! Haar quotient law gives absolute continuity by the two-sheet
description; no measurable disintegration is required. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {θ : C1 → C1}

theorem lift_ac (h : Measurable θ) {ν : Measure Square}
    (hp : MeasurePreserving (quotient θ) ν area) : ν ≪ area := by
  intro s hs
  obtain ⟨A,ha,hm,hn⟩ := exists_measurable_superset_of_null hs
  let B := A ∪ H ⁻¹' A
  have hb : MeasurableSet B := hm.union (hm.preimage H_preserves.measurable)
  have hz : area B = 0 := by
    unfold B
    exact measure_union_null hn ((H_preserves.measure_preimage hm.nullMeasurableSet).trans hn)
  let E := choosePoint θ ⁻¹' B
  have he : MeasurableSet E := hb.preimage (choosePoint_meas h)
  have hu : quotient θ ⁻¹' E = B := by
    ext p
    change choosePoint θ (quotient θ p) ∈ B ↔ p ∈ B
    rcases preimages θ p with hl|hl
    · exact iff_of_eq (congrArg (· ∈ B) hl.symm)
    · conv_rhs => rw [hl]
      simp only [B,mem_union,mem_preimage]
      rw [H_twice _,or_comm]
  have h1 := hp.measure_preimage he.nullMeasurableSet
  have h2 := (quotient_measure h).measure_preimage he.nullMeasurableSet
  rw [hu] at h1 h2
  exact measure_mono_null (ha.trans subset_union_left) (h1.trans (h2.symm.trans hz))
end Witness.Torus
end
end

/-! ## Witness.TorusCharacters -/

/-! The two coordinate characters generate the full Borel structure. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

open MeasurableSpace
def phase : C(C1,ℂ) := fourier 1

theorem phase_inj : Function.Injective phase := by
  intro x y h
  simp only [phase,fourier_one] at h
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

theorem phase_norm (x) : ‖phase x‖ = 1 := by
  rw [phase,fourier_one,Circle.norm_coe]

theorem phase_add (x y) : phase (x+y) = phase x * phase y := by
  simp only [phase,fourier_one,AddCircle.toCircle_add]
  rfl

theorem coord_gen (a b : C1) (π : Square → C1) (hm : Measurable π)
    (z : C1) (h : ∀ x, π ((bottom a b).act step x) = z + π x) :
    MeasurableSpace.comap π (inferInstance : MeasurableSpace C1) ≤
      generateFrom (characterSets (bottom a b)) := by
  rw [comap_eq_generateFrom]
  apply generateFrom_le
  rintro _ ⟨A,hA,rfl⟩
  refine measurableSet_generateFrom ⟨phase ∘ π,phase z,phase.continuous.measurable.comp hm,
    fun x => phase_norm _,phase_norm _,.of_forall (fun x => ?_),phase '' A,
    (phase.continuous.measurableEmbedding phase_inj).measurableSet_image' hA,?_⟩
  · simp only [Function.comp_apply,h,phase_add]
  · rw [preimage_comp,preimage_image_eq _ phase_inj]

theorem bottom_discrete (a b : C1) : DiscreteSpectrum (bottom a b) := by
  apply le_antisymm _ (characterSets_le _)
  exact sup_le (coord_gen a b Prod.fst measurable_fst a (fun x => by rw [bottom,rotate]; rfl))
    (coord_gen a b Prod.snd measurable_snd ((2:ℕ) • b) (fun x => by rw [bottom,rotate]; rfl))
end Witness.Torus
end
end

/-! ## Witness.FullFactor -/

/-! Full Kronecker factor of the analytic skew rotation. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {a b : C1} {g : C(C1,ℝ)} {θ : C1 → C1} {S : Set ℕ}

theorem full_factor (hm : Measurable θ)
    (he : ∀ᵐ x ∂m, θ (x+a) - θ x = (2:ℕ) • wrap (g x))
    (hf : FlipLimit (rotor a b g) H S) (hr : Recurring S) :
    Kronecker (rotor a b g) (bottom a b) (quotient θ) ∧ ¬ DiscreteSpectrum (rotor a b g) := by
  obtain ⟨A,hA,ha⟩ := sheet hm
  refine ⟨⟨quotient_measure hm,intertwine he (measurePreserving_fst (ν := m)),
    bottom_discrete _ _,?_⟩,hf.strong.not_discrete hr.colors hA ha⟩
  intro f h
  have hj := hf.strong.fixed hr.colors h
  have hp := pull_ae hf.preserves hf.twice f
  rw [hj] at hp
  exact ⟨⇑f ∘ choosePoint θ, (Lp.stronglyMeasurable f).measurable.comp (choosePoint_meas hm),
    H_factors θ hp.symm⟩
end Witness.Torus
end
end

/-! ## Witness.UniqueSkew -/

/-! Uniqueness upstairs via ergodicity, not via uniform rigidity. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

theorem pushed_unique {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X}
    [IsProbabilityMeasure ν] {π : X → Y} (hm : Measurable π) {T : X → X}
    (hT : MeasurePreserving T ν ν) {R : Dyn Y} (hR : UniqueLaw R)
    (he : ∀ᵐ x ∂ν, π (T x) = R.act step (π x)) : MeasurePreserving π ν R.measure := by
  have h : IsProbabilityMeasure (ν.map π) := ⟨by rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  refine ⟨hm,hR _ h ⟨(R.preserves step).measurable,?_⟩⟩
  rw [Measure.map_map (R.preserves step).measurable hm,
    Measure.map_congr (show R.act step ∘ π =ᵐ[ν] π ∘ T from he.mono fun _ h => h.symm),
    ← Measure.map_map hm hT.measurable,hT.map_eq]

theorem unique_skew {a b : C1} {g : C(C1,ℝ)} {θ : C1 → C1} {P : ℕ → ℕ}
    (h : HitsBoxes P a b) (hm : Measurable θ)
    (he : ∀ᵐ x ∂m, θ (x+a) - θ x = (2:ℕ) • wrap (g x))
    (hk : Kronecker (rotor a b g) (bottom a b) (quotient θ)) :
    UniqueLaw (rotor a b g) := by
  intro ν hν hf
  have hp : MeasurePreserving Prod.fst ν m := by
    refine pushed_unique measurable_fst hf (first_unique h) (.of_forall fun p => ?_)
    rw [rotor_step,rotate]
    exact add_comm _ _
  have hq : MeasurePreserving (quotient θ) ν area :=
    pushed_unique (quotient_meas hm) hf (bottom_unique h) (intertwine he hp)
  exact (hk.ergodic (bottom_unique h).ergodic).eq_of_absolutelyContinuous hf (lift_ac hm hq)
end Witness.Torus
end
end

/-! ## Witness.Minimal -/

/-! A proper orbit closure would support a second invariant probability. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {T : Dyn X}

theorem minimal_of_unique [T.measure.IsOpenPosMeasure] (h : UniqueLaw T)
    (hc : Continuous (T.act step)) : AllOrbits T := by
  intro x
  let D := range fun g => T.act g x
  have hd : MapsTo (T.act step) D D := by
    rintro _ ⟨g,rfl⟩
    exact ⟨step*g,congrFun (T.act_mul step g) x⟩
  have hn : (closure D).Nonempty := ⟨T.act 1 x,subset_closure ⟨1,rfl⟩⟩
  obtain ⟨ν,hm,_,hp,hs⟩ := exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant
    isClosed_closure.isCompact hn hc.continuousOn (hd.closure hc) hc.measurable
  rw [h ν hp hm,Measure.support_eq_univ] at hs
  exact fun y => hs (mem_univ y)

theorem rotor_continuous (a b : C1) (g : C(C1,ℝ)) :
    Continuous ((rotor a b g).act step) := by
  rw [funext (rotor_step a b g)]
  fun_prop

theorem rotor_minimal {a b : C1} {g : C(C1,ℝ)}
    (h : UniqueLaw (rotor a b g)) : AllOrbits (rotor a b g) := by
  have hm : (rotor a b g).measure.IsOpenPosMeasure :=
    inferInstanceAs area.IsOpenPosMeasure
  exact minimal_of_unique h (rotor_continuous _ _ _)
end Witness.Torus
end
end

/-! ## Witness.AnalyticRotor -/

/-! Global real analytic lifts for the skew rotation and its inverse. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def liftForward (a b : C1) (g : C(C1,ℝ)) (p : Cover) : Cover :=
  (p.1+rep a,p.2+rep b+g (wrap p.1))
def liftBack (a b : C1) (g : C(C1,ℝ)) (p : Cover) : Cover :=
  (p.1-rep a,p.2-rep b-g (wrap (p.1-rep a)))

variable (a b : C1) {g : C(C1,ℝ)}
theorem projected (g : C(C1,ℝ)) (x) :
    project (liftForward a b g x) = (rotor a b g).act step (project x) := by
  simp only [project,liftForward,map_add,rep_wrap,rotor_step]

theorem projected_back (g : C(C1,ℝ)) (x) :
    project (liftBack a b g x) = (rotor a b g).act step⁻¹ (project x) := by
  have ht : liftForward a b g (liftBack a b g x) = x := by
    simp only [liftForward,liftBack,sub_add_cancel]
    exact Prod.ext rfl (by dsimp only; abel)
  have he := projected a b g (liftBack a b g x)
  rw [ht] at he
  rw [he,undo]

theorem analytic_diffeo (hg : ∀ t : ℝ, AnalyticAt ℝ (fun t => g (wrap t)) t) :
    AnalyticDiffeomorphism (rotor a b g) := by
  have hu : Continuous (generator (rotor a b g)).toEquiv := rotor_continuous _ _ _
  refine ⟨⟨hu.homeoOfEquivCompactToT2,rfl,rfl⟩,⟨liftForward a b g,?_,projected _ _ _⟩,
    ⟨liftBack a b g,?_,projected_back _ _ _⟩⟩
  · intro x
    have hh := (hg x.1).comp (analyticAt_fst (p := x) (𝕜 := ℝ))
    exact (analyticAt_fst.add (analyticAt_const (v := rep a))).prod
      ((analyticAt_snd.add (analyticAt_const (v := rep b))).add hh)
  · intro x
    have h1 : AnalyticAt ℝ (fun p : Cover => p.1-rep a) x :=
      analyticAt_fst.sub (analyticAt_const (v := rep a))
    exact h1.prod ((analyticAt_snd.sub (analyticAt_const (v := rep b))).sub ((hg _).comp h1))
end Witness.Torus
end
end

/-! ## Witness.Distality -/

/-! Distality for all integer iterates, not just for the positive
times in the chosen set. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

def Keeps (f : Square → Square) : Prop :=
  ∀ p q, dist (f p).1 (f q).1 = dist p.1 q.1 ∧
    (p.1 = q.1 → dist (f p).2 (f q).2 = dist p.2 q.2)

theorem keeps_advance (a b : C1) (g : C(C1,ℝ)) (n : ℕ) :
    Keeps (advance (rotor a b g) n) := by
  intro p q
  rw [rotor_iterate,rotor_iterate]
  refine ⟨dist_add_right _ _ _,?_⟩
  dsimp only
  intro h
  rw [h,dist_add_right]

theorem keeps_inverse {T : Dyn Square} {n : ZZ} (h : Keeps (T.act n)) :
    Keeps (T.act n⁻¹) := by
  intro p q
  obtain ⟨h₁,h₂⟩ := h (T.act n⁻¹ p) (T.act n⁻¹ q)
  have hr (x) : T.act n (T.act n⁻¹ x) = x := by simpa using undo T n⁻¹ x
  rw [hr,hr] at h₁ h₂
  refine ⟨h₁.symm,fun he => (h₂ ?_).symm⟩
  rw [he,dist_self] at h₁
  exact dist_eq_zero.mp h₁.symm

theorem keeps_all (a b : C1) (g : C(C1,ℝ)) (n : ZZ) :
    Keeps ((rotor a b g).act n) := by
  obtain ⟨z,rfl⟩ := Multiplicative.ofAdd.surjective n
  cases z with
  | ofNat n => exact keeps_advance a b g n
  | negSucc n =>
    exact keeps_inverse (T := rotor a b g) (n := atTime (n+1))
      (keeps_advance a b g (n+1))

theorem distal (a b : C1) (g : C(C1,ℝ)) : Distal (rotor a b g) := by
  intro p q h
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun he => h (Prod.ext h1 he)
    refine ⟨_,dist_pos.mpr h2,fun n => ?_⟩
    rw [Prod.dist_eq,← (keeps_all a b g n p q).2 h1]
    exact le_max_right _ _
  · refine ⟨_,dist_pos.mpr h1,fun n => ?_⟩
    rw [Prod.dist_eq,← (keeps_all a b g n p q).1]
    exact le_max_left _ _
end Witness.Torus
end
end

/-! ## Witness.AnalyticWitness -/

/-! The analytic witness, on the selected odometer periods. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

/-- The upper distal-rank bound is exhibited by the actual circle
skew product over a rotation (rotor); the lower bound is the explicit
failure of discrete spectrum. The given map to the rotation by
(a, 2b) is the whole Kronecker factor. -/
def AnalyticWitness (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ (a b : C1) (g : C(C1,ℝ)) (θ : C1 → C1), Measurable θ ∧
    (∀ x, AnalyticAt ℝ (fun t => g (wrap t)) x) ∧
    let T := rotor a b g
    T.measure = area ∧
    (∀ p, T.act step p = (p.1+a,p.2+b+wrap (g p.1))) ∧
    AnalyticDiffeomorphism T ∧ Distal T ∧ AllOrbits T ∧ UniqueLaw T ∧
    Kronecker T (rotation area (a,(2:ℕ) • b)) (quotient θ) ∧ ¬ DiscreteSpectrum T ∧
    FlipLimit T H S ∧ ∃ K : Set Square, IsCompact K ∧ Avoids T S η K



variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

set_option maxHeartbeats 800000 in
include D in
theorem analytic_witness {η : ℝ} (he : Budget e (η/100)) (hη : 0 < η) (hu : η < 1/2)
    (ha : ∀ j, Accurate (T j) (e j)) (hp : ∀ j, 0 < P j)
    {L : ℕ → ℕ} (h : HitsBoxes L a b) (hr : Recurring (along T P)) :
    AnalyticWitness (along T P) η := by
  let g := D.skewFunction he.sum
  have hu' (i) : e i < 1 :=
    ((he.sum.le_tsum i (fun j _ => (he.positive j).le)).trans_lt he.total).trans (by linarith)
  have hf := D.flip he hu ha hp
  have ht := D.theta_step he ha hu'
  obtain ⟨hk,hn⟩ := full_factor (a := a) (b := b) (g := g) D.theta_meas ht hf hr
  have hv := unique_skew (g := g) (θ := D.theta) h D.theta_meas ht hk
  exact ⟨a,b,g,D.theta,D.theta_meas,D.analytic he.sum,rfl,rotor_step _ _ _,
    analytic_diffeo a b (g := g) (D.analytic he.sum),distal a b g,rotor_minimal (g := g) hv,hv,hk,hn,hf,
    D.avoids he hη hu ha hp⟩
end Score
end Witness.Torus
end
end

/-! ## Witness.MomentPairs -/

/-! Fourth moments for bounded centered sums on finite product spaces.
Pair statistics use two matchings, so there is no appeal to an
independence assertion for overlapping pairs. -/
section
noncomputable section
namespace Witness.Random
open Finset

variable {Ω : Type*} [Fintype Ω]
def total (S : Finset ℕ) (f : ℕ → Ω → ℝ) (x : Ω) := ∑ i ∈ S, f i x

def Centered (f : ℕ → Ω → ℝ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ A ⊆ S, i ∉ A → ∀ h : ℝ → ℝ,
    ∑ x, h (total A f x) * f i x = 0

theorem Centered.mono {f : ℕ → Ω → ℝ} {S S' : Finset ℕ} (h : Centered f S) (hs : S' ⊆ S) :
    Centered f S' := fun i hi A ha => h i (hs hi) A (ha.trans hs)

omit [Fintype Ω] in
theorem insert_total {A : Finset ℕ} {i : ℕ} (hi : i ∉ A) (f : ℕ → Ω → ℝ) (x : Ω) :
    total (insert i A) f x = total A f x + f i x := by
  simp [total,hi,add_comm]

theorem moment2 {f : ℕ → Ω → ℝ} (hf : ∀ i x, |f i x| ≤ 1)
    {S : Finset ℕ} (hc : Centered f S) :
    ∑ x, (total S f x)^2 ≤ S.card * (Fintype.card Ω : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [total]
  | @insert i A hi ih =>
    have he := hc i (mem_insert_self _ _) A (subset_insert _ _) hi (fun x => 2*x)
    specialize ih (hc.mono (subset_insert _ _))
    calc
      _ ≤ ∑ x, ((total A f x)^2 + (2*total A f x)*f i x + 1) := by
        apply sum_le_sum
        intro x _
        rw [insert_total hi]
        have ht := pow_le_pow_left₀ (abs_nonneg _) (hf i x) 2
        rw [sq_abs] at ht
        linarith
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,he,card_insert_of_notMem hi]
        simp
        linarith

theorem fourth_step {x y : ℝ} (h : |y| ≤ 1) :
    (x+y)^4 ≤ (x^4 + 4*x^3*y) + 8*x^2 + 3 := by
  have hy := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hy
  have hxy := mul_le_mul_of_nonneg_left hy (sq_nonneg x)
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h 4
  rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ y^4)] at h4
  nlinarith [sq_nonneg (x*y-y^2)]

theorem moment4 {f : ℕ → Ω → ℝ} (hf : ∀ i x, |f i x| ≤ 1)
    {S : Finset ℕ} (hc : Centered f S) :
    ∑ x, (total S f x)^4 ≤ 4*(S.card : ℝ)^2 * Fintype.card Ω := by
  induction S using Finset.induction_on with
  | empty => simp [total]
  | @insert i A hi ih =>
    have he := hc i (mem_insert_self _ _) A (subset_insert _ _) hi (fun x => 4*x^3)
    have ha := hc.mono (subset_insert _ _)
    specialize ih ha
    calc
      _ ≤ ∑ x, ((total A f x)^4 + 4*(total A f x)^3*f i x + 8*(total A f x)^2 + 3) := by
        apply sum_le_sum
        intro x _
        rw [insert_total hi]
        exact fourth_step (hf i x)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,he,← mul_sum,card_insert_of_notMem hi]
        simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        linarith [moment2 hf ha,Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)]
end Witness.Random
end
end

/-! ## Witness.Letters -/

/-! The placement bits come from independent uniform four-letter symbols. -/
section
noncomputable section
namespace Witness.Random
open Finset
abbrev Letter := Fin 4
abbrev Word (r : ℕ) := Fin r → Letter

def bit (u : Letter) : Bool := decide (u = 0)
def prob (a : Bool) : ℝ := if a then 1/4 else 3/4
def test (a b : Bool) (u v : Letter) : ℝ :=
  (if bit u = a ∧ bit v = b then (1 : ℝ) else 0) - prob a * prob b

theorem test_bound (a b u v) : |test a b u v| ≤ 1 := by
  unfold test
  split <;> cases a <;> cases b <;> norm_num [prob]

theorem test_zero (a b : Bool) : ∑ u : Letter, ∑ v : Letter, test a b u v = 0 := by
  simp only [Letter,Fin.sum_univ_four]
  cases a <;> cases b <;> norm_num [test,prob,bit]

theorem test_zero_shift (a b : Bool) (x y : Letter) :
    ∑ u : Letter, ∑ v : Letter, test a b (x+u) (y+v) = 0 := by
  rw [← test_zero a b]
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun u =>
    Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ => rfl

variable {r : ℕ}

def read (w : Word r) (i : ℕ) : Letter := if h : i < r then w ⟨i,h⟩ else 0

def change (r i j : ℕ) (u v : Letter) : Equiv.Perm (Word r) :=
  Equiv.addRight (fun k => if k.val = i then u else if k.val = j then v else 0)

theorem change_at {i j : ℕ} (hi : i < r) (hj : j < r) (hn : i ≠ j)
    (w : Word r) (u v : Letter) :
    read (change r i j u v w) i = read w i + u ∧
    read (change r i j u v w) j = read w j + v := by
  simp [change,read,hi,hj,Ne.symm hn]

theorem change_away {i j k : ℕ} (h : k ≠ i) (h' : k ≠ j)
    (w : Word r) (u v : Letter) :
    read (change r i j u v w) k = read w k := by
  by_cases hk : k < r <;> simp [change,read,h,h',hk]

def score (r d : ℕ) (a b : Bool) (i : ℕ) (w : Word r) : ℝ :=
  test a b (read w i) (read w (i+d))

theorem balanced {i d : ℕ} (hd : 0 < d) (hi : i+d < r) (a b : Bool)
    (F : Word r → ℝ) (hF : ∀ x u v, F (change r i (i+d) u v x) = F x) :
    ∑ x, F x * score r d a b i x = 0 := by
  let G := fun x => F x * score r d a b i x
  have he (u v : Letter) : ∑ x, G (change r i (i+d) u v x) = ∑ x, G x :=
    Fintype.sum_equiv (change r i (i+d) u v) _ _ fun _ => rfl
  have h : ∑ x, ∑ u : Letter, ∑ v : Letter, G (change r i (i+d) u v x) = 0 := by
    apply sum_eq_zero
    intro x _
    have hs (u v : Letter) : G (change r i (i+d) u v x) =
        F x * test a b (read x i + u) (read x (i+d) + v) := by
      obtain ⟨hu,hv⟩ := change_at (i := i) (by omega) hi (by omega) x u v
      unfold G score
      rw [hF,hu,hv]
    simp_rw [hs,← mul_sum,test_zero_shift,mul_zero]
  rw [sum_comm] at h
  have hh (u) : ∑ x, ∑ v : Letter, G (change r i (i+d) u v x) =
      ∑ _v : Letter, ∑ x, G x := by rw [sum_comm]; simp_rw [he]
  simp_rw [hh] at h
  simpa [Letter,G] using h
end Witness.Random
end
end

/-! ## Witness.Matching -/

section
noncomputable section
namespace Witness.Random
open Finset

def matching (S : Finset ℕ) (d : ℕ) (e : Bool) :=
  S.filter fun i => decide (i/d % 2 = 0) = e

theorem different {d : ℕ} (hd : 0 < d) (i : ℕ) :
    decide (i/d % 2 = 0) ≠ decide ((i+d)/d % 2 = 0) := by
  rw [Nat.add_div_right _ hd]
  simp
  omega

theorem centered_match {r d : ℕ} {S : Finset ℕ} (hd : 0 < d)
    (hs : ∀ i ∈ S, i+d < r) (a b e : Bool) :
    Centered (score r d a b) (matching S d e) := by
  intro i hi A ha he h
  obtain ⟨hi',hi''⟩ := mem_filter.mp hi
  apply balanced hd (hs i hi') a b
  intro x u v
  apply congrArg h
  apply sum_congr rfl
  intro k hk
  have hh := (mem_filter.mp (ha hk)).2
  have hn : k ≠ i := fun eq => he (eq ▸ hk)
  have hl : k ≠ i+d := by
    rintro rfl
    exact different hd i (hi''.trans hh.symm)
  have hr : k+d ≠ i := by
    rintro rfl
    exact different hd k (hh.trans hi''.symm)
  unfold score
  rw [change_away hn hl,change_away hr (by omega)]

theorem fourth_bound {r d : ℕ} {S : Finset ℕ} (hd : 0 < d)
    (hs : ∀ i ∈ S, i+d < r) (a b e : Bool) :
    ∑ x, (total (matching S d e) (score r d a b) x)^4 ≤
      4*(r : ℝ)^2 * Fintype.card (Word r) := by
  apply (moment4 (fun _ _ => test_bound _ _ _ _) (centered_match hd hs a b e)).trans
  have h : (matching S d e).card ≤ r := by
    apply le_trans _ (card_range r).le
    apply card_le_card
    intro i hi
    have := hs i (mem_filter.mp hi).1
    exact mem_range.mpr (by omega)
  gcongr
end Witness.Random
end
end

/-! ## Witness.Energy -/

/-! One word simultaneously controls O(r) prescribed pair counts. -/
section
noncomputable section
namespace Witness.Random
open Finset

theorem simultaneous {r : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hr : 64 / δ^4 < (r : ℝ))
    {J : Type} [Fintype J] (hj : Fintype.card J ≤ 16*r) (F : J → Word r → ℝ)
    (h : ∀ j, ∑ w, (F j w)^4 ≤ 4*(r : ℝ)^2 * Fintype.card (Word r)) :
    ∃ w, ∀ j, |F j w| < δ * r := by
  have hp : 0 < (r : ℝ) := lt_trans (by positivity) hr
  have hs := (div_lt_iff₀ (show 0 < δ^4 by positivity)).mp hr
  have hcard : (Fintype.card J : ℝ) ≤ 16*r := by exact_mod_cast hj
  have hx : (0 : ℝ) < Fintype.card (Word r) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  by_contra! hn
  have hc : ∑ _ : Word r, (δ*r)^4 ≤ ∑ w, ∑ j, (F j w)^4 := by
    refine sum_le_sum fun w _ => ?_
    obtain ⟨j,hj'⟩ := hn w
    have hw := pow_le_pow_left₀ (by positivity) hj' 4
    rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ (F j w)^4)] at hw
    exact hw.trans (single_le_sum (f := fun i => (F i w)^4)
      (fun _ _ => by positivity) (mem_univ j))

  rw [sum_comm] at hc
  have he := hc.trans (sum_le_sum (s := univ) (fun j _ => h j))
  simp only [sum_const,card_univ,nsmul_eq_mul] at he
  linarith [mul_le_mul_of_nonneg_right hcard (by positivity :
    0 ≤ 4*(r : ℝ)^2 * Fintype.card (Word r)),
    mul_lt_mul_of_pos_right hs (by positivity : 0 < (r : ℝ)^3 * Fintype.card (Word r))]

abbrev Family (r : ℕ) := Fin r × Bool × Bool × Bool × Bool

theorem word_exists {r : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hr : 64 / δ^4 < (r : ℝ))
    (S : ℕ → Bool → Finset ℕ)
    (hs : ∀ d e, ∀ i ∈ S d e, i+d < r) :
    ∃ w : Word r, ∀ d, 0 < d → d ≤ r → ∀ t a b e,
      |total (matching (S d t) d e) (score r d a b) w| < δ*r := by
  let F := fun z : Family r =>
    total (matching (S (z.1.val+1) z.2.1) (z.1.val+1) z.2.2.2.2)
      (score r (z.1.val+1) z.2.2.1 z.2.2.2.1)

  have hj : Fintype.card (Family r) ≤ 16*r := by
    simp [Family]
    omega
  obtain ⟨w,hw⟩ := simultaneous hd hr hj F (fun z => fourth_bound
    (Nat.succ_pos z.1.val) (hs _ z.2.1) _ _ _)
  refine ⟨w,?_⟩
  rintro (_|d) h hd' t a b e
  · omega
  exact hw (⟨d,by omega⟩,t,a,b,e)
end Witness.Random
end
end

/-! ## Witness.Chart -/

/-! Tower rearrangements. At each cut we extend an injection on
the non-reserve levels to an honest permutation of a finite cycle. -/
section
noncomputable section
namespace Witness
namespace Tower
open Filter Finset

structure Chart (q : ℕ) where
  read : ℕ → ℕ
  back : ℕ → ℕ
  lt : ∀ {a}, a < q → read a < q
  back_lt : ∀ {a}, a < q → back a < q
  inv : ∀ {a}, a < q → back (read a) = a
  right : ∀ {a}, a < q → read (back a) = a

namespace Chart
variable {q : ℕ}

def initial (q : ℕ) : Chart q := ⟨id,id,id,id,fun _ => rfl,fun _ => rfl⟩

theorem inj (A : Chart q) {a b} (ha : a < q) (hb : b < q)
    (h : A.read a = A.read b) : a = b := by
  rw [← A.inv ha, ← A.inv hb, h]

def extend (σ : Equiv.Perm (Fin q)) : Chart q where
  read n := if h : n < q then (σ ⟨n,h⟩).val else n
  back n := if h : n < q then (σ.symm ⟨n,h⟩).val else n
  lt := by intro n h; simp [h]
  back_lt := by intro n h; simp [h]
  inv := by intro n h; simp [h]
  right := by intro n h; simp [h]

end Chart

structure Offsets where
  e : ℕ → ℕ
  small : ∀ i, e i ≤ 1
  first : e 0 = 0

namespace Offsets
variable (E : Offsets)
def start (q i : ℕ) := q*i - E.e i

theorem start_eq {q : ℕ} (hp : 0 < q) (i : ℕ) :
    E.start q i + E.e i = q*i := by
  apply Nat.sub_add_cancel
  cases i with
  | zero => simp [E.first]
  | succ i => exact (E.small _).trans (Nat.mul_pos hp (Nat.succ_pos _))

theorem gap {q i j : ℕ} (hp : 0 < q) (h : i < j) :
    E.start q i + (q-1) ≤ E.start q j := by
  have hh := Nat.mul_le_mul_left q (show i+1 ≤ j from h)
  rw [Nat.mul_succ] at hh
  have := E.small j
  have := E.start_eq hp i
  have := E.start_eq hp j
  omega

theorem level_lt {q r i a : ℕ} (hi : i < r) (ha : a+1 < q) :
    E.start q i + a + 1 < q*r := by
  have h := grid_bound hi ha
  unfold start
  omega

theorem same {q i j a b : ℕ} (ha : a+1 < q) (hb : b+1 < q)
    (h : E.start q i + a = E.start q j + b) : i = j ∧ a = b := by
  have hp : 0 < q := by omega
  rcases lt_trichotomy i j with hi|rfl|hi
  · have := E.gap hp hi
    omega
  · exact ⟨rfl,Nat.add_left_cancel h⟩
  · have := E.gap hp hi
    omega

theorem build {q r Q : ℕ} (hp : 0 < q) (he : q*r = Q) (A : Chart q) :
    ∃ B : Chart Q, ∀ m < Q, A.read (m % q) + 1 < q →
      B.read m = E.start q (m/q) + A.read (m % q) := by
  let α := {m : Fin Q // A.read (m.val % q) + 1 < q}
  let f := fun m : α => m.val
  let g : α → Fin Q := fun m =>
    ⟨E.start q (m.val.val / q) + A.read (m.val.val % q),
      (Nat.lt_succ_self _).trans ((E.level_lt (Nat.div_lt_of_lt_mul
        (m.val.isLt.trans_eq he.symm)) m.property).trans_eq he)⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext h
  have hg : Function.Injective g := by
    intro a b h
    obtain ⟨h1,h2⟩ := E.same a.property b.property (congrArg Fin.val h)
    have h3 := A.inj (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) h2
    apply Subtype.ext
    apply Fin.ext
    have := Nat.div_add_mod a.val.val q
    rw [h1,h3,Nat.div_add_mod] at this
    exact this.symm
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨Chart.extend σ,?_⟩
  intro m hm hm'
  change (if h : m < Q then (σ ⟨m,h⟩).val else m) = _
  rw [dite_eq_left hm]
  exact congrArg Fin.val (hσ ⟨⟨m,hm⟩,hm'⟩)
end Offsets

end Tower
end Witness
end
end

/-! ## Witness.Plan -/

/-! Level coordinates and their uniform law. -/
section
noncomputable section
namespace Witness.Tower
open MeasureTheory Filter Finset
variable {X : Type*} [MeasurableSpace X]

structure Plan (C : Clock X) where
  E : ℕ → Offsets
  A : ∀ j, Chart (C.P j)
  put : ∀ j m, m < C.P (j+1) → (A j).read (m % C.P j) + 1 < C.P j →
    (A (j+1)).read m = (E j).start (C.P j) (m / C.P j) + (A j).read (m % C.P j)

namespace Plan
variable {C : Clock X}

def cuts (C : Clock X) (E : ℕ → Offsets) : Plan C where
  E := E
  A := Nat.rec (motive := fun i => Chart (C.P i)) (Chart.initial _)
    (fun j A => ((E j).build (C.positive j) (C.factor j) A).choose)
  put j := ((E j).build (C.positive j) (C.factor j) _).choose_spec

variable (B : Plan C)

def level (j : ℕ) (x : X) := (B.A j).read (C.read j x)

theorem bound (j : ℕ) (x : X) : B.level j x < C.P j := (B.A j).lt (C.bound j x)

theorem meas (j : ℕ) : Measurable (B.level j) :=
  (measurable_of_countable (B.A j).read).comp (C.measurable j)

theorem raw (j : ℕ) (x : X) : (B.A j).back (B.level j x) = C.read j x :=
  (B.A j).inv (C.bound _ _)

theorem stack {j : ℕ} {x : X} (hx : B.level j x + 1 < C.P j) :
    B.level (j+1) x = (B.E j).start (C.P j) (C.digit j x) + B.level j x := by
  have h := B.put j _ (C.bound (j+1) x)
  rw [C.compatible (Nat.le_succ j)] at h
  exact h hx

theorem lower {j k : ℕ} {x y : X} (hj : j ≤ k) (h : B.level k x = B.level k y) :
    B.level j x = B.level j y := by
  have hh := congrArg (B.A k).back h
  rw [B.raw,B.raw] at hh
  exact congrArg (B.A j).read (by rw [← C.compatible hj x,← C.compatible hj y,hh])

theorem exhausts : Exhausts B.level := by
  constructor
  · intro j k hj
    refine ⟨fun m => (B.A j).read ((B.A k).back m % C.P j),funext fun x => ?_⟩
    simp only [Function.comp_apply,B.raw,C.compatible hj]
    rfl
  · apply le_antisymm
    · apply le_trans (le_of_eq C.exhausts.generates)
      apply MeasurableSpace.generateFrom_le
      rintro _ ⟨j,D,rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨j,(B.A j).back ⁻¹' D,?_⟩
      ext x; simp only [Set.mem_preimage,B.raw]
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨j,D,rfl⟩
      exact (B.meas j) (Set.to_countable D).measurableSet

theorem point (j a : ℕ) (ha : a < C.P j) :
    C.R.measure.real {x | B.level j x = a} = 1 / C.P j := by
  have eq : {x | B.level j x = a} =
      C.read j ⁻¹' (({(B.A j).back a} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,mem_coe,mem_singleton]
    constructor
    · intro h
      rw [← B.raw j x,h]
    · intro h
      rw [level,h,(B.A j).right ha]
  rw [eq,C.mass _ _ (singleton_subset_iff.mpr (mem_range.mpr ((B.A j).back_lt ha))),
      card_singleton,Nat.cast_one]

theorem mass (j : ℕ) (D : Finset ℕ) (hd : D ⊆ range (C.P j)) :
    C.R.measure.real (B.level j ⁻¹' (D : Set ℕ)) = D.card / (C.P j : ℝ) := by
  rw [read_measure (B.meas j) D _ (fun a h => B.point j a (mem_range.mp (hd h)))]
  ring

end Plan
end Witness.Tower
end
end

/-! ## Witness.Transport -/

/-! Replacing a raw initial string by another one, leaving the higher
digits untouched, is a translation on the original odometer. -/
section
noncomputable section
namespace Witness.Clock
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] (C : Clock X)

def jump (j : ℕ) (x : X) (b : ℕ) : ZZ := atTime b * (atTime (C.read j x))⁻¹

theorem zeroed (j : ℕ) (x : X) :
    C.read j (C.R.act (atTime (C.read j x))⁻¹ x) = 0 := by
  let y := C.R.act (atTime (C.read j x))⁻¹ x
  have he : advance C.R (C.read j x) y = x := by
    simpa [advance,y] using undo C.R (atTime (C.read j x))⁻¹ x
  have h := C.rotate j (C.read j x) y
  rw [he] at h
  change C.read j y = 0
  have ha := C.bound j x
  have hb := C.bound j y
  by_cases hl : C.read j y + C.read j x < C.P j
  · rw [Nat.mod_eq_of_lt hl] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : C.P j ≤ C.read j y + C.read j x),
      Nat.mod_eq_of_lt (by omega : C.read j y + C.read j x - C.P j < C.P j)] at h
    omega

theorem edited {j b : ℕ} (hb : b < C.P j) (x : X) :
    C.read j (C.R.act (C.jump j x b) x) = b := by
  rw [jump,C.R.act_mul,Function.comp_apply]
  change C.read j (advance C.R b _) = b
  rw [C.rotate,C.zeroed,Nat.zero_add,Nat.mod_eq_of_lt hb]

theorem untouched {j k b : ℕ} (hb : b < C.P j) (h : j ≤ k) (x : X) :
    C.digit k (C.R.act (C.jump j x b) x) = C.digit k x := by
  let y := C.R.act (atTime (C.read j x))⁻¹ x
  have hy : C.read j y = 0 := C.zeroed _ _
  have he : advance C.R (C.read j x) y = x := by
    simpa [advance,y] using undo C.R (atTime (C.read j x))⁻¹ x
  have h₁ := C.unchanged (x := y) (n := b) (by simpa [hy] using hb) h
  have h₂ := C.unchanged (x := y) (n := C.read j x) (by simpa [hy] using C.bound j x) h
  rw [he] at h₂
  rw [jump,C.R.act_mul,Function.comp_apply]
  exact h₁.trans h₂.symm

theorem extend_jump {j b : ℕ} (hb : b < C.P j) (x : X) :
    C.jump (j+1) x (C.read (j+1) (C.R.act (C.jump j x b) x)) = C.jump j x b := by
  rw [C.split j (C.R.act _ x),C.untouched hb le_rfl x,C.edited hb]
  unfold jump
  rw [C.split j x,atTime_add,atTime_add]
  simp only [mul_inv_rev]
  rw [mul_assoc,← mul_assoc (atTime b),mul_comm (atTime b * _),← mul_assoc,mul_inv_cancel,one_mul]
end Witness.Clock
end
end

/-! ## Witness.Regular -/

/-! The invariant full-measure interior of the towers. -/
section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory Finset
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C)

def core (m j : ℕ) : Set X := {x | m ≤ B.level j x ∧ B.level j x + m + 1 < C.P j}

theorem core_meas (m j : ℕ) : MeasurableSet (B.core m j) :=
  (B.meas j) (Set.to_countable {a | m ≤ a ∧ a + m + 1 < C.P j}).measurableSet

theorem core_mass (m j : ℕ) :
    1 - (2*(m : ℝ)+1) * (1 / C.P j) ≤ C.R.measure.real (B.core m j) := by
  let D := Ico m (C.P j - (m+1))
  have hd : D ⊆ range (C.P j) :=
    fun a ha => mem_range.mpr ((mem_Ico.mp ha).2.trans_le (Nat.sub_le _ _))
  have he : B.core m j = B.level j ⁻¹' (D : Set ℕ) := by
    ext x
    change m ≤ B.level j x ∧ B.level j x + m + 1 < C.P j ↔ B.level j x ∈ D
    rw [mem_Ico]
    omega

  rw [he,B.mass _ _ hd]
  have hh : C.P j ≤ D.card + (2*m+1) := by
    unfold D; rw [Nat.card_Ico]; omega
  have hr : (C.P j : ℝ) ≤ D.card + (2*(m : ℝ)+1) := by exact_mod_cast hh
  have hp : 0 < (C.P j : ℝ) := Nat.cast_pos.mpr (C.positive j)
  field_simp
  linarith

def regular (x : X) : Prop := ∀ m, ∀ᶠ j in atTop, x ∈ B.core m j

theorem regular_meas : MeasurableSet {x | B.regular x} := by
  have he : {x | B.regular x} = ⋂ m, ⋃ n : ℕ, ⋂ j ≥ n, B.core m j := by
    ext; simp [regular,eventually_atTop]
  rw [he]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => B.core_meas m j

theorem ae_regular {b : ℝ} (hb : Budget (fun j => 1/(C.P j : ℝ)) b) :
    ∀ᵐ x ∂C.R.measure, B.regular x := by
  apply ae_all_iff.mpr
  intro m
  exact ((hb.scale (show 0 < 2*(m : ℝ)+1 by positivity)).good (B.core_meas m)
    (B.core_mass m)).2

end Witness.Tower.Plan
end
end

/-! ## Witness.Link -/

/-! A finite move inside a tower persists on every higher tower. -/
section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C)

/-- The time is n. The realizing translation on the original
odometer is g. At level j this move stays in the tower. -/
structure Link (j : ℕ) (n : ZZ) (x : X) (g : ZZ) : Prop where
  source : B.level j x + 1 < C.P j
  target : B.level j (C.R.act g x) + 1 < C.P j
  offset : (B.level j (C.R.act g x) : ℤ) = B.level j x + n.toAdd
  exact_move : C.jump j x (C.read j (C.R.act g x)) = g

variable {B} {j k : ℕ} {n g g' : ZZ} {x : X}

theorem Link.unique (h : B.Link j n x g) (h' : B.Link j n x g') : g = g' := by
  have he : B.level j (C.R.act g x) = B.level j (C.R.act g' x) := by
    exact_mod_cast h.offset.trans h'.offset.symm
  have hr := congrArg (B.A j).back he
  rw [B.raw,B.raw] at hr
  exact h.exact_move.symm.trans ((congrArg (C.jump j x) hr).trans h'.exact_move)

theorem Link.digit (h : B.Link j n x g) (hk : j ≤ k) :
    C.digit k (C.R.act g x) = C.digit k x := by
  have e := C.untouched (C.bound j (C.R.act g x)) hk x
  rwa [h.exact_move] at e

theorem Link.succ (h : B.Link j n x g) : B.Link (j+1) n x g := by
  constructor
  · rw [B.stack h.source]
    exact ((B.E j).level_lt (C.digit_lt j x) h.source).trans_eq (C.factor j)
  · rw [B.stack h.target]
    exact ((B.E j).level_lt (C.digit_lt j _) h.target).trans_eq (C.factor j)
  · rw [B.stack h.target,B.stack h.source,h.digit le_rfl,Nat.cast_add,Nat.cast_add,h.offset,
      add_assoc]
  · have e := C.extend_jump (C.bound j (C.R.act g x)) x
    rwa [h.exact_move] at e

theorem Link.up (h : B.Link j n x g) (hk : j ≤ k) : B.Link k n x g := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.succ

theorem link_exists (B : Plan C) {j : ℕ} {n : ZZ} {x : X}
    (hx : B.level j x + 1 < C.P j) (lo : 0 ≤ (B.level j x : ℤ) + n.toAdd)
    (hi : (B.level j x : ℤ) + n.toAdd + 1 < C.P j) : ∃ g, B.Link j n x g := by
  let l := ((B.level j x : ℤ) + n.toAdd).toNat
  have hl : l + 1 < C.P j := by unfold l; omega
  have hlt : l < C.P j := by omega
  let g := C.jump j x ((B.A j).back l)
  have he : C.read j (C.R.act g x) = (B.A j).back l :=
    C.edited ((B.A j).back_lt hlt) _
  have hu : B.level j (C.R.act g x) = l := by rw [level,he,(B.A j).right hlt]
  refine ⟨g,hx,by rw [hu]; exact hl,by rw [hu]; exact Int.toNat_of_nonneg lo,?_⟩
  rw [he]
end Witness.Tower.Plan
end
end

/-! ## Witness.Motion -/

/-! Consistency of the limiting action, including inverses. -/
section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C)

open scoped Classical
def Motion (n : ZZ) (x : X) (g : ZZ) : Prop :=
  if B.regular x then ∀ᶠ j in atTop, B.Link j n x g else g = 1

theorem motion_exists (n : ZZ) (x : X) : ∃ g, B.Motion n x g := by
  by_cases h : B.regular x
  · obtain ⟨j,hj⟩ := (h n.toAdd.natAbs).exists
    unfold core at hj
    change n.toAdd.natAbs ≤ B.level j x ∧ B.level j x + n.toAdd.natAbs + 1 < C.P j at hj
    obtain ⟨g,hg⟩ := B.link_exists (n := n) (j := j) (x := x)
      (by omega) (by omega) (by omega)
    refine ⟨g,?_⟩
    rw [Motion,ite_eq_left h]
    exact (eventually_ge_atTop j).mono fun _ hk => hg.up hk
  · exact ⟨1,by simp [Motion,h]⟩

def shiftBy (n : ZZ) (x : X) := (B.motion_exists n x).choose

def move (n : ZZ) (x : X) := C.R.act (B.shiftBy n x) x

theorem realizes (n : ZZ) (x : X) : B.Motion n x (B.shiftBy n x) :=
  (B.motion_exists n x).choose_spec

variable {B} {j : ℕ} {x : X} {n n' g g' : ZZ}

theorem Motion.unique (h : B.Motion n x g) (h' : B.Motion n x g') : g = g' := by
  unfold Motion at *
  split at h <;> rename_i hx
  · rw [ite_eq_left hx] at h'
    obtain ⟨_,he,he'⟩ := (h.and h').exists
    exact he.unique he'
  · rw [ite_eq_right hx] at h'
    exact h.trans h'.symm

theorem Link.realizes (h : B.Link j n x g) (hx : B.regular x) :
    B.shiftBy n x = g := by
  apply (B.realizes n x).unique
  rw [Motion,ite_eq_left hx]
  exact (eventually_ge_atTop j).mono fun _ hk => h.up hk

theorem Motion.regular (h : B.Motion n x g) (hx : B.regular x) :
    B.regular (C.R.act g x) := by
  rw [Motion,ite_eq_left hx] at h
  intro m
  filter_upwards [hx (m+n.toAdd.natAbs),h] with j hj hg
  change m + n.toAdd.natAbs ≤ _ ∧ B.level j x + (m+n.toAdd.natAbs) + 1 < _ at hj
  change m ≤ _ ∧ _ + m + 1 < _
  have := hg.offset
  omega

theorem Link.comp (h : B.Link j n x g) (h' : B.Link j n' (C.R.act g x) g') :
    B.Link j (n'*n) x (g'*g) := by
  refine ⟨h.source,?_,?_,?_⟩
  · rw [C.R.act_mul]; exact h'.target
  · rw [C.R.act_mul,Function.comp_apply,h'.offset,h.offset]
    change _ = _ + (n'.toAdd + n.toAdd)
    omega
  · rw [C.R.act_mul,Function.comp_apply]
    have e := congrArg₂ (· * ·) h'.exact_move h.exact_move
    unfold Clock.jump at *
    rw [mul_assoc,← mul_assoc _ (atTime (C.read j (C.R.act g x))) _,inv_mul_cancel,
      one_mul] at e
    exact e

theorem Motion.comp (h : B.Motion n x g) (h' : B.Motion n' (C.R.act g x) g') :
    B.Motion (n'*n) x (g'*g) := by
  by_cases hx : B.regular x
  · have hy := h.regular hx
    rw [Motion,ite_eq_left hx] at h ⊢
    rw [Motion,ite_eq_left hy] at h'
    exact (h.and h').mono fun _ he => he.1.comp he.2
  · rw [Motion,ite_eq_right hx] at h ⊢
    subst g
    simpa [C.R.act_one,Motion,hx] using h'

variable (B)
theorem move_mul (a b : ZZ) : B.move (a*b) = B.move a ∘ B.move b := by
  funext x
  have he := (B.realizes (a*b) x).unique
    ((B.realizes b x).comp (B.realizes a (B.move b x)))
  rw [move,he,C.R.act_mul]
  rfl

theorem move_one : B.move 1 = id := by
  funext x
  have h : B.Motion 1 x 1 := by
    unfold Motion
    split
    next hx =>
      filter_upwards [hx 0] with j hj
      have ho : B.level j x + 1 < C.P j := by simpa [core] using hj
      refine ⟨ho,by simpa [C.R.act_one],?_,?_⟩
      · simp [C.R.act_one]
      · simp [Clock.jump,C.R.act_one]
    · rfl
  rw [move,(B.realizes 1 x).unique h,C.R.act_one]

end Witness.Tower.Plan
end
end

/-! ## Witness.Full -/

/-! A bijective measurable piecewise translation of a probability
action preserves measure. Applied to tower motion, with no passage
to an unspecified mod-zero transformation. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X]

instance : Countable ZZ := inferInstanceAs (Countable ℤ)

theorem full_group (R : Dyn X) (σ : X → ZZ)
    (hm : ∀ g, MeasurableSet {x | σ x = g})
    (hf : Function.Bijective (fun x => R.act (σ x) x)) :
    MeasurePreserving (fun x => R.act (σ x) x) R.measure R.measure := by
  let F := fun x => R.act (σ x) x
  let D (A : Set X) (g : ZZ) := {x | σ x = g} ∩ R.act g ⁻¹' A
  have hd (A : Set X) : F ⁻¹' A = ⋃ g, D A g := by
    ext x
    simp [F,D]
  have he (A : Set X) (ha : MeasurableSet A) (g : ZZ) : MeasurableSet (D A g) :=
    (hm g).inter (ha.preimage (R.preserves g).measurable)
  have hF : Measurable F := fun A ha => by rw [hd]; exact MeasurableSet.iUnion (he A ha)
  refine ⟨hF,Measure.ext fun A ha => ?_⟩
  let E (g : ZZ) := R.act g⁻¹ ⁻¹' D A g
  have he' (g : ZZ) : MeasurableSet (E g) := (he A ha g).preimage (R.preserves _).measurable
  have re (g : ZZ) {y : X} (h : y ∈ E g) : F (R.act g⁻¹ y) = y := by
    change σ (R.act g⁻¹ y) = g ∧ _ at h
    unfold F
    rw [h.1]
    simpa using undo R g⁻¹ y

  have hU : A = ⋃ g, E g := by
    ext y
    rw [mem_iUnion]
    constructor
    · intro hy
      obtain ⟨x,rfl⟩ := hf.2 y
      refine ⟨σ x,?_⟩
      change R.act (σ x)⁻¹ (R.act (σ x) x) ∈ D A (σ x)
      rw [undo]
      exact ⟨rfl,hy⟩
    · rintro ⟨g,hg⟩
      have h : R.act g (R.act g⁻¹ y) ∈ A := hg.2
      simpa [show R.act g (R.act g⁻¹ y) = y by simpa using undo R g⁻¹ y] using h
  have hD : Pairwise (Function.onFun Disjoint (D A)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (hi.1.symm.trans hj.1)
  have hE : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    apply disjoint_left.mpr
    intro y hi hj
    have eq := hf.1 ((re i hi).trans (re j hj).symm)
    exact disjoint_left.mp (hD hij) (show R.act i⁻¹ y ∈ D A i from hi)
      (eq.symm ▸ (show R.act j⁻¹ y ∈ D A j from hj))
  change R.measure.map F A = _
  rw [Measure.map_apply hF ha,hd,measure_iUnion hD (he A ha)]
  conv_rhs => rw [hU,measure_iUnion hE he']
  exact tsum_congr fun g => ((R.preserves g⁻¹).measure_preimage
    (he A ha g).nullMeasurableSet).symm
end Witness
end
end

/-! ## Witness.TowerAction -/

/-! The rank-one base action. -/
section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C)

theorem link_meas (n g : ZZ) (j : ℕ) : MeasurableSet {x | B.Link j n x g} := by
  let D : Set (ℕ × ℕ) := {p |
    (B.A j).read p.1 + 1 < C.P j ∧
    (B.A j).read p.2 + 1 < C.P j ∧
    ((B.A j).read p.2 : ℤ) = (B.A j).read p.1 + n.toAdd ∧
    atTime p.2 * (atTime p.1)⁻¹ = g}
  have hm := (C.measurable j).prodMk ((C.measurable j).comp (C.R.preserves g).measurable)
  apply (hm (Set.to_countable D).measurableSet).congr
  ext x
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.source,h.target,h.offset,h.exact_move⟩⟩

theorem shift_meas (n g : ZZ) : MeasurableSet {x | B.shiftBy n x = g} := by
  have eq : {x | B.shiftBy n x = g} =
      ({x | B.regular x} ∩ ⋃ j, {x | B.Link j n x g}) ∪
      ({x | B.regular x}ᶜ ∩ { _x : X | g = 1}) := by
    ext x
    simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_iUnion,mem_compl_iff]
    constructor
    · intro h
      have h' := B.realizes n x
      rw [h,Motion] at h'
      by_cases hx : B.regular x
      · rw [ite_eq_left hx] at h'
        exact Or.inl ⟨hx,h'.exists⟩
      · rw [ite_eq_right hx] at h'
        exact Or.inr ⟨hx,h'⟩
    · rintro (⟨hx,j,hj⟩|⟨hx,rfl⟩)
      · exact hj.realizes hx
      · exact (B.realizes n x).unique (by simp [Motion,hx])
  rw [eq]
  refine (B.regular_meas.inter (MeasurableSet.iUnion (B.link_meas n g))).union
    (B.regular_meas.compl.inter ?_)
  by_cases hg : g = 1 <;> simp [hg]

theorem inverse (n : ZZ) : Function.LeftInverse (B.move n⁻¹) (B.move n) := by
  intro x
  change (B.move n⁻¹ ∘ B.move n) x = _
  rw [← B.move_mul,inv_mul_cancel,B.move_one]; rfl

def base : Dyn X where
  measure := C.R.measure
  probability := inferInstance
  act := B.move
  act_one := B.move_one
  act_mul := B.move_mul
  preserves n := by
    have hr : Function.RightInverse (B.move n⁻¹) (B.move n) := by
      simpa [Function.RightInverse] using B.inverse n⁻¹
    exact full_group C.R (B.shiftBy n) (B.shift_meas n)
      ⟨(B.inverse n).injective,hr.surjective⟩

variable {B} {x : X} {n : ZZ} {j : ℕ}
theorem live (hx : B.regular x) (n : ZZ) : B.regular (B.base.act n x) :=
  (B.realizes n x).regular hx

theorem local_motion (hx : B.regular x) (hs : B.level j x + 1 < C.P j)
    (lo : 0 ≤ (B.level j x : ℤ) + n.toAdd)
    (hi : (B.level j x : ℤ) + n.toAdd + 1 < C.P j) :
    (B.level j (B.base.act n x) : ℤ) = B.level j x + n.toAdd ∧
    ∀ k ≥ j, C.digit k (B.base.act n x) = C.digit k x := by
  obtain ⟨g,hg⟩ := B.link_exists hs lo hi
  have he : B.base.act n x = C.R.act g x := by
    change C.R.act (B.shiftBy n x) x = _
    rw [hg.realizes hx]
  rw [he]
  exact ⟨hg.offset,fun _ hk => hg.digit hk⟩
end Witness.Tower.Plan
end
end

/-! ## Witness.TowerExtension -/

/-! The label cocycle over the rearranged base. -/
section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory Finset
open scoped Classical
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C) (T : ℕ → Tile)

def delta (n : ZZ) (x : X) (j : ℕ) :=
  C.label T j (B.base.act n x) - C.label T j x

def coc (n : ZZ) (x : X) : ZMod 2 :=
  if ∀ᶠ j in atTop, B.delta T n x j = 1 then 1 else 0

theorem coc_meas (n : ZZ) : Measurable (B.coc T n) := by
  apply Measurable.ite _ measurable_const measurable_const
  have eq : {x | ∀ᶠ j in atTop, B.delta T n x j = 1} =
      ⋃ k : ℕ, ⋂ j ≥ k, {x | B.delta T n x j = 1} := by
    ext; simp [eventually_atTop]
  rw [eq]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_eq_fun ?_ measurable_const
  exact ((C.label_meas T j).comp (B.base.preserves n).measurable).sub (C.label_meas T j)

theorem stabilized {n : ZZ} {x : X} {j : ℕ}
    (h : ∀ i ≥ j, C.digit i (B.base.act n x) = C.digit i x) :
    ∀ᶠ k in atTop, B.delta T n x k = B.delta T n x j := by
  filter_upwards [eventually_ge_atTop j] with k hk
  unfold delta Clock.label
  rw [← sum_sub_distrib,← sum_sub_distrib]
  symm
  refine sum_subset (range_mono hk) (fun i _ hi => ?_)
  simp only [Clock.word,h i (show j ≤ i by simpa using hi),sub_self]

theorem coc_of_eventually {n : ZZ} {x : X} {a : ZMod 2}
    (h : ∀ᶠ k in atTop, B.delta T n x k = a) : B.coc T n x = a := by
  unfold coc
  split
  next h1 => exact (h1.and h).exists.choose_spec.1.symm.trans (h1.and h).exists.choose_spec.2
  next h1 =>
    have hn : a ≠ 1 := fun e => h1 (h.mono fun _ hm => hm.trans e)
    exact (show ∀ a : ZMod 2, a ≠ 1 → 0 = a by decide) _ hn

theorem eventual_coc (n : ZZ) (x : X) :
    ∀ᶠ k in atTop, B.delta T n x k = B.coc T n x := by
  have h := B.realizes n x
  unfold Motion at h
  split at h
  · obtain ⟨j,hj⟩ := h.exists
    have he := B.stabilized T (n := n) (x := x) (j := j) fun _ hk => hj.digit hk
    rw [B.coc_of_eventually T he]
    exact he
  · have he : B.base.act n x = x := by
      change C.R.act (B.shiftBy n x) x = x
      rw [h,C.R.act_one]; rfl
    simp [coc,delta,he]
    exact ⟨0,fun _ _ x => ⟨x,le_rfl⟩⟩

theorem coc_mul (n m : ZZ) (x : X) :
    B.coc T (n*m) x = B.coc T n (B.base.act m x) + B.coc T m x := by
  obtain ⟨j,hu,hv,hw⟩ := ((B.eventual_coc T (n*m) x).and
    ((B.eventual_coc T n (B.base.act m x)).and (B.eventual_coc T m x))).exists
  rw [← hu,← hv,← hw]
  unfold delta
  rw [B.base.act_mul,Function.comp_apply]
  abel

def system : Dyn (X × ZMod 2) where
  measure := C.R.measure.prod coin
  probability := inferInstance
  act n p := (B.base.act n p.1,B.coc T n p.1 + p.2)
  act_one := by
    funext p
    have h : B.coc T 1 p.1 = 0 := B.coc_of_eventually T
      (.of_forall fun _ => by simp [delta,B.base.act_one])
    simp [h,B.base.act_one]
  act_mul n m := by
    funext p
    simp only [Function.comp_apply,B.base.act_mul,B.coc_mul,add_assoc]
  preserves n := (B.base.preserves n).skew_product (g := fun x a => B.coc T n x + a)
    (((B.coc_meas T n).comp measurable_fst).add measurable_snd)
    (.of_forall fun x => (measurePreserving_add_left coin (B.coc T n x)).map_eq)

theorem swap_commutes : Function.Commute ((B.system T).act step) swap := by
  intro p
  change (B.base.act step p.1, B.coc T step p.1 + (1+p.2)) = (B.base.act step p.1, 1+(B.coc T step p.1 + p.2))
  rw [add_left_comm]
end Witness.Tower.Plan
end
end

/-! ## Witness.View -/

/-! Tower coordinates normalized by the partial label. -/
section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Finset
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C) (T : ℕ → Tile)

abbrev Point (X : Type*) := X × ZMod 2

def view (j : ℕ) (p : Point X) : ℕ × ZMod 2 :=
  (B.level j p.1,p.2-C.label T j p.1)

def obs (j : ℕ) (p : Point X) := (B.level j p.1,p.2)

theorem obs_exhausts : Exhausts B.obs := B.exhausts.fiber

theorem label_from_level {j : ℕ} {x y : X} (he : B.level j x = B.level j y) :
    C.label T j x = C.label T j y := by
  apply sum_congr rfl
  intro i hi
  have h := congrArg (B.A (i+1)).back (B.lower (show i+1 ≤ j from mem_range.mp hi) he)
  rw [B.raw,B.raw] at h
  rw [Clock.word,Clock.word,Clock.digit,Clock.digit,h]

theorem sees {j k : ℕ} {p p' : Point X} (hk : k ≤ j)
    (he : B.view T j p = B.view T j p') : B.obs k p = B.obs k p' := by
  obtain ⟨hl,hf⟩ := Prod.mk.inj he
  rw [B.label_from_level T hl] at hf
  exact Prod.ext (B.lower hk hl) (sub_left_inj.mp hf)

theorem within {j : ℕ} {n : ZZ} {p : Point X} {b : ℕ} (hp : B.regular p.1)
    (hs : B.level j p.1 + 1 < C.P j) (ht : b+1 < C.P j)
    (he : (b : ℤ) = B.level j p.1 + n.toAdd) :
    B.view T j ((B.system T).act n p) = (b,(B.view T j p).2) := by
  have h := local_motion (n := n) hp hs
    (by omega) (by omega)
  have hc := B.coc_of_eventually T (B.stabilized T h.2)
  apply Prod.ext
  · change B.level j (B.base.act n p.1) = b
    exact_mod_cast h.1.trans he.symm
  · change B.coc T n p.1 + p.2 - C.label T j (B.base.act n p.1) = p.2 - C.label T j p.1
    rw [hc,delta]
    abel

theorem next_view (j : ℕ) (p : Point X) :
    (B.view T (j+1) p).2 = (B.view T j p).2 - (T j).color (C.digit j p.1) := by
  simp only [view,Clock.label,sum_range_succ,Clock.word,sub_add_eq_sub_sub]

theorem unstack {j a i : ℕ} {x : X}
    (hi : i < C.radix j) (ha : a+1 < C.P j)
    (he : B.level (j+1) x = (B.E j).start (C.P j) i + a) :
    C.digit j x = i ∧ B.level j x = a := by
  let b := (B.A j).back a
  have hl : b < C.P j := (B.A j).back_lt (by omega)
  have hb : (B.A j).read b = a := (B.A j).right (by omega)
  have hr := (grid_bound hi hl).trans_eq (C.factor j)
  have h := B.put j _ hr (by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hl,hb]; exact ha)
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hl,hb,Nat.mul_add_div (C.positive j),Nat.div_eq_of_lt hl,
    Nat.add_zero] at h
  have hh := (B.A (j+1)).inj (C.bound (j+1) x) hr (he.trans h.symm)
  rw [Clock.digit,hh,Nat.mul_add_div (C.positive j),Nat.div_eq_of_lt hl,Nat.add_zero,
    level,← C.compatible (Nat.le_succ j) x,hh,Nat.mul_add_mod,Nat.mod_eq_of_lt hl,hb]
  exact ⟨rfl,rfl⟩

end Witness.Tower.Plan
end
end

/-! ## Witness.Cross -/

/-! Exact comparison of two copies, at all safe internal levels. -/
section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C) (T : ℕ → Tile)

theorem crossing {j : ℕ} {n : ZZ} {p : Point X} {i b : ℕ} (hp : B.regular p.1)
    (hs : B.level j p.1 + 1 < C.P j) (ht : b+1 < C.P j) (hi : i < C.radix j)
    (he : (((B.E j).start (C.P j) i + b : ℕ) : ℤ) =
      ((B.E j).start (C.P j) (C.digit j p.1) + B.level j p.1 : ℕ) + n.toAdd) :
    B.view T j ((B.system T).act n p) =
      (b,(B.view T j p).2 + ((T j).color i - (T j).color (C.digit j p.1))) := by

  have h1 : B.level (j+1) p.1 + 1 < C.P (j+1) := by
    rw [B.stack hs]
    exact ((B.E j).level_lt (C.digit_lt j p.1) hs).trans_eq (C.factor j)
  rw [← B.stack hs] at he
  have hv := B.within T hp h1 (((B.E j).level_lt hi ht).trans_eq (C.factor j)) he
  let y := (B.system T).act n p
  have hu := B.unstack (x := y.1) hi ht (congrArg Prod.fst hv)
  have h2 := congrArg Prod.snd hv
  change (B.view T (j+1) y).2 = (B.view T (j+1) p).2 at h2
  rw [B.next_view,B.next_view,hu.1] at h2
  refine Prod.ext hu.2 ?_
  change (B.view T j y).2 = (B.view T j p).2 +
    ((T j).color i - (T j).color (C.digit j p.1))
  rw [sub_eq_iff_eq_add.mp h2]
  abel

theorem offset {j d i n b : ℕ} {p : Point X} (hp : B.regular p.1)
    (hs : B.level j p.1 + 1 < C.P j) (ht : b+1 < C.P j) (hi : i+d < C.radix j)
    (hcol : C.digit j p.1 = i)
    (he : b + C.P j*d + (B.E j).e i = B.level j p.1 + n + (B.E j).e (i+d)) :
    B.view T j (advance (B.system T) n p) =
      (b,(B.view T j p).2 + ((T j).color (i+d) - (T j).color i)) := by
  subst i
  refine B.crossing T hp hs ht hi ?_
  have h1 := (B.E j).start_eq (C.positive j) (C.digit j p.1)
  have h2 := (B.E j).start_eq (C.positive j) (C.digit j p.1+d)
  rw [Nat.mul_add] at h2
  change _ = _ + (n : ℤ)
  omega
end Witness.Tower.Plan
end
end

/-! ## Witness.Displace -/

/-! At good columns, the long move agrees on all old observations
with the flip composed with one of the three short moves. -/
section
noncomputable section
namespace Witness.Tower

def Offsets.error (e : Offsets) (i d : ℕ) : ZZ :=
  Multiplicative.ofAdd ((e.e (i+d) : ℤ) - e.e i)

theorem Offsets.error_small (e : Offsets) (i d : ℕ) :
    -1 ≤ (e.error i d).toAdd ∧ (e.error i d).toAdd ≤ 1 := by
  have := e.small i
  have := e.small (i+d)
  change -1 ≤ (e.e (i+d) : ℤ) - e.e i ∧ (e.e (i+d) : ℤ) - e.e i ≤ 1
  omega

namespace Plan
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C) (T : ℕ → Tile)
theorem flip_view (j : ℕ) (p : Point X) :
    B.view T j (swap p) = ((B.view T j p).1,(B.view T j p).2 + 1) := by
  simp only [view,swap]
  congr 1
  abel

theorem compare {j k d : ℕ} {p : Point X} (hk : k ≤ j)
    (hp : B.regular p.1) (hs : p.1 ∈ B.core 2 j) (hg : p.1 ∈ C.good T j)
    (hd : d ∈ (T j).moves) :
    B.obs k (advance (B.system T) (C.P j*d) p) =
      B.obs k (swap ((B.system T).act ((B.E j).error (C.digit j p.1) d) p)) := by
  change 2 ≤ B.level j p.1 ∧ B.level j p.1 + 2 + 1 < C.P j at hs
  obtain ⟨hi,hf,_⟩ := (T j).copies_flip (i := C.digit j p.1) (r := C.radix j) hg hd
  let t := (B.E j).error (C.digit j p.1) d
  have he := (B.E j).error_small (C.digit j p.1) d
  change -1 ≤ t.toAdd ∧ t.toAdd ≤ 1 at he
  let b := ((B.level j p.1 : ℤ) + t.toAdd).toNat
  have heq : (b : ℤ) = B.level j p.1 + t.toAdd := Int.toNat_of_nonneg (by omega)
  have hb : b+1 < C.P j := by omega
  have ha : B.level j p.1+1 < C.P j := by omega
  have hw := B.within T hp ha hb heq

  have he' : t.toAdd = ((B.E j).e (C.digit j p.1+d) : ℤ) - (B.E j).e (C.digit j p.1) := rfl
  have hv := B.offset T (n := C.P j*d) hp ha hb hi rfl (by omega)
  apply B.sees T hk
  rw [hv,hf,add_sub_cancel_left,B.flip_view,hw]

theorem safe_zero {n : ZZ} {p : Point X}
    (hp : B.regular p.1) (hs : ∀ j, p.1 ∈ B.core 2 j)
    (he : -1 ≤ n.toAdd ∧ n.toAdd ≤ 1) :
    ((B.system T).act n p).2 = p.2 := by
  have hs0 : 2 ≤ B.level 0 p.1 ∧ B.level 0 p.1 + 2 + 1 < C.P 0 := hs 0
  have h := local_motion (n := n) (j := 0) hp (by omega) (by omega) (by omega)
  change B.coc T n p.1 + p.2 = p.2
  rw [B.coc_of_eventually T (B.stabilized T h.2)]
  simp [delta,Clock.label]

theorem avoid_point {p : Point X} (hr : B.regular p.1) (hs : ∀ j, p.1 ∈ B.core 2 j)
    (hg : ∀ j, p.1 ∈ C.good T j) {n : ℕ} (hn : n ∈ along T C.P) :
    (advance (B.system T) n p).2 = 1 + p.2 := by
  obtain ⟨j,d,hd,rfl⟩ := hn
  have h := congrArg Prod.snd (B.compare T (p := p) (Nat.zero_le j) hr (hs j) (hg j) hd)
  exact h.trans (congrArg (1+·) (B.safe_zero T (p := p) hr hs
    ((B.E j).error_small (C.digit j p.1) d)))

end Plan
end Witness.Tower
end
end

/-! ## Witness.TowerAvoid -/

/-! One large avoiding event works for *any* placement errors. -/
section
noncomputable section
namespace Witness.Tower
open MeasureTheory Set Filter
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

structure SpaceRoom (C : Clock X) (T : ℕ → Tile) (ε : ℕ → ℝ) (η : ℝ) : Prop where
  places : Placed C T ε (η/8)
  heights : Budget (fun j => 1/(C.P j : ℝ)) (η/8)

namespace Plan
variable (B : Plan C)

def retained (T : ℕ → Tile) : Set X :=
  {x | B.regular x} ∩ ((⋂ j, B.core 2 j) ∩ (⋂ j, C.good T j))

theorem retained_meas : MeasurableSet (B.retained T) :=
  B.regular_meas.inter ((MeasurableSet.iInter (B.core_meas 2)).inter
    (MeasurableSet.iInter (C.good_meas T)))

theorem safe_mass (h : SpaceRoom C T ε η) :
    1 - 5*(η/8) < C.R.measure.real (⋂ j, B.core 2 j) := by
  have he := (h.heights.scale (by norm_num : (0 : ℝ) < 2*(↑(2 : ℕ) : ℝ)+1)).good
    (B.core_meas 2) (B.core_mass 2)
  norm_num at he
  linarith [he.1]

theorem retained_mass (h : SpaceRoom C T ε η) (hη : 0 < η) :
    1 - 2*η < C.R.measure.real (B.retained T) := by
  let A := ⋂ j, B.core 2 j
  let D := ⋂ j, C.good T j
  have he : B.retained T =ᵐ[C.R.measure] A ∩ D := by
    filter_upwards [B.ae_regular h.heights] with x hx
    exact propext ⟨fun hx' => hx'.2,fun hx' => ⟨hx,hx'⟩⟩
  rw [measureReal_congr he]
  have hu := measureReal_mono (μ := C.R.measure) (subset_univ (A ∪ D))
  rw [probReal_univ] at hu
  have eq := measureReal_union_add_inter (μ := C.R.measure) (s := A) (t := D)
    (MeasurableSet.iInter (C.good_meas T))
  have hA : 1-5*(η/8) < C.R.measure.real A := B.safe_mass h
  have hD : 1-2*(η/8) < C.R.measure.real D := h.places.many.1
  linarith

theorem avoids (h : SpaceRoom C T ε η) (hη : 0 < η) :
    ∃ A, Avoids (B.system T) (along T C.P) η A := by
  refine ⟨(B.retained T) ×ˢ {0}, B.retained_meas.prod (measurableSet_singleton _),?_,?_⟩
  · change 1/2 - η < (C.R.measure.prod coin).real _
    rw [measureReal_prod_prod,coin_point]
    linarith [B.retained_mass h hη]
  · intro n hn
    apply eq_empty_of_forall_notMem
    rintro p ⟨⟨⟨hx,hs,hg⟩,ha⟩,hb⟩
    change p.2 = 0 at ha
    have he : (advance (B.system T) n p).2 = 0 := hb.2
    rw [B.avoid_point T (p := p) hx (mem_iInter.mp hs) (mem_iInter.mp hg) hn,ha] at he
    exact (show (1 : ZMod 2) + 0 ≠ 0 by decide) he

theorem eventual_core (h : SpaceRoom C T ε η) (m : ℕ) :
    ∀ᵐ x ∂C.R.measure, ∀ᶠ j in atTop, x ∈ B.core m j :=
  (B.ae_regular h.heights).mono fun _ hx => hx m

end Plan
end Witness.Tower
end
end

/-! ## Witness.Flat -/

/-! Placement constant on copies of a full word. -/
section
noncomputable section
namespace Witness.Tower
open MeasureTheory Set Filter

def flat (T : Tile) : Offsets where
  e i := if i/T.len % 3 = 2 then 1 else 0
  small i := by split <;> decide
  first := by simp

theorem flat_error {i d r : ℕ} {T : Tile} (hi : i ∈ T.copies r) (hd : d ∈ T.moves) :
    (flat T).error i d = 1 := by
  have he := (T.copies_flip hi hd).2.2
  simp [Offsets.error,flat,he]

variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

def rigidPlan (C : Clock X) (T : ℕ → Tile) := Plan.cuts C (fun j => flat (T j))

namespace Plan
theorem swap_preserves (B : Plan C) (T : ℕ → Tile) :
    MeasurePreserving swap (B.system T).measure (B.system T).measure :=
  swap_measure C.R.measure

theorem good_both (B : Plan C) (h : SpaceRoom C T ε η) :
    ∀ᵐ p ∂(B.system T).measure, B.regular p.1 ∧
      ∀ᶠ j in atTop, p.1 ∈ B.core 2 j ∧ p.1 ∈ C.good T j := by
  have hm : MeasurePreserving Prod.fst (B.system T).measure C.R.measure :=
    measurePreserving_fst (ν := coin)
  filter_upwards [hm.quasiMeasurePreserving.ae (B.ae_regular h.heights),
    hm.quasiMeasurePreserving.ae h.places.many.2] with p hr hg
  exact ⟨hr,(hr 2).and hg⟩
end Plan

theorem flat_flip (h : SpaceRoom C T ε η) :
    FlipLimit ((rigidPlan C T).system T) swap (along T C.P) := by
  let B := rigidPlan C T
  have ht : StrongFlip (B.system T).koopmanRep (pull (B.swap_preserves T) swap_twice)
      (along T C.P) := by
    refine strong_of_tests B.obs_exhausts (B.swap_preserves T) swap_twice ?_
    intro k
    filter_upwards [B.good_both h] with p hp
    apply via_along
    filter_upwards [eventually_ge_atTop k,hp.2] with j hj hg
    intro d hd
    have hu := B.compare T (p := p) hj hp.1 hg.1 hg.2 hd
    have he : (B.E j).error (C.digit j p.1) d = 1 :=
      flat_error (r := C.radix j) hg.2 hd
    rwa [he,(B.system T).act_one] at hu
  exact ⟨B.swap_preserves T,swap_twice,B.swap_commutes T,ht,
    ht.doubles (pull_involutive _ _)⟩

end Witness.Tower
end
end

/-! ## Witness.Columns -/

/-! Exact independence of the new column index and all old tests. -/
section
noncomputable section
namespace Witness.Clock
open MeasureTheory Filter Finset
variable {X : Type*} [MeasurableSpace X] (C : Clock X)

def weight (j : ℕ) (I : Finset ℕ) := (I.card : ℝ) / C.radix j

def col (j : ℕ) (I : Finset ℕ) : Set (X × ZMod 2) := {p | C.digit j p.1 ∈ I}

theorem col_meas (j : ℕ) (I : Finset ℕ) : MeasurableSet (C.col j I) :=
  ((C.digit_meas j).comp measurable_fst) (Set.Finite.measurableSet (finite_toSet I))

theorem weight_range {j : ℕ} {I : Finset ℕ} (hi : I ⊆ range (C.radix j)) :
    C.weight j I ∈ Set.Icc (0 : ℝ) 1 := by
  unfold weight
  refine ⟨by positivity,(div_le_one (Nat.cast_pos.mpr (C.radix_pos j))).mpr ?_⟩
  exact Nat.cast_le.mpr ((card_le_card hi).trans_eq (card_range _))

theorem digit_joint (j : ℕ) {I : Finset ℕ} (hi : I ⊆ range (C.radix j)) (A : Set ℕ) :
    C.R.measure.real ((C.digit j ⁻¹' (I : Set ℕ)) ∩ (C.read j ⁻¹' A)) =
      C.weight j I * C.R.measure.real (C.read j ⁻¹' A) := by
  classical
  let D := (range (C.P j)).filter (· ∈ A)
  have hd : D ⊆ range (C.P j) := filter_subset _ _
  have he : C.read j ⁻¹' A = C.read j ⁻¹' (D : Set ℕ) := by
    ext x; simp [D,C.bound j x]

  let G := grid (C.P j) I D
  have hG : G ⊆ range (C.P (j+1)) := by
    intro a ha
    obtain ⟨⟨i,k⟩,hik,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr ((grid_bound (mem_range.mp (hi (mem_product.mp hik).1))
      (mem_range.mp (hd (mem_product.mp hik).2))).trans_eq (C.factor j))
  have he' : (C.digit j ⁻¹' (I : Set ℕ)) ∩ (C.read j ⁻¹' (D : Set ℕ)) =
      C.read (j+1) ⁻¹' (G : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨h1,h2⟩
      exact mem_image.mpr ⟨(C.digit j x,C.read j x),mem_product.mpr ⟨h1,h2⟩,
        (C.split j x).symm⟩
    · intro hx
      obtain ⟨⟨i,k⟩,hik,h⟩ := mem_image.mp hx
      have hk := mem_range.mp (hd (mem_product.mp hik).2)
      change C.P j*i+k = C.read (j+1) x at h
      change C.digit j x ∈ I ∧ C.read j x ∈ D
      rw [digit,← C.compatible (Nat.le_succ j) x,← h,Nat.mul_add_mod,Nat.mod_eq_of_lt hk,
        Nat.mul_add_div (C.positive j),Nat.div_eq_of_lt hk,Nat.add_zero]
      exact mem_product.mp hik
  rw [he,he',C.mass _ _ hG,C.mass _ _ hd,weight,← C.factor j,Nat.cast_mul]
  unfold G
  rw [grid_card hd,Nat.cast_mul]
  ring
end Witness.Clock
end
end

/-! ## Witness.ColumnJoint -/

/-! Factoring cylinder probabilities with the two-point fiber. -/
section
noncomputable section
namespace Witness.Clock
open MeasureTheory Filter Finset
variable {X : Type*} [MeasurableSpace X] (C : Clock X)

def law : Measure (X × ZMod 2) := C.R.measure.prod coin
instance : IsProbabilityMeasure C.law := by unfold law; infer_instance

def test (j : ℕ) (p : X × ZMod 2) := (C.read j p.1,p.2)
theorem test_exhausts : Exhausts C.test := C.exhausts.fiber

theorem factor_col {j : ℕ} {I : Finset ℕ} (hi : I ⊆ range (C.radix j)) (A : Set (ℕ × ZMod 2)) :
    C.law.real (C.col j I ∩ (C.test j ⁻¹' A)) =
      C.weight j I * C.law.real (C.test j ⁻¹' A) := by
  let D := fun a : ZMod 2 => {n | (n,a) ∈ A}
  let E := fun a : ZMod 2 => (C.read j ⁻¹' D a) ×ˢ ({a} : Set (ZMod 2))

  have h : C.test j ⁻¹' A = E 0 ∪ E 1 := by
    ext p
    rcases (show ∀ e : ZMod 2, e=0 ∨ e=1 by decide) p.2 with he|he <;>
      simp [E,D,test,he]
  have hd : Disjoint (E 0) (E 1) := by
    exact Set.disjoint_left.mpr fun p h0 h1 =>
      zero_ne_one (α := ZMod 2) (Eq.trans (Eq.symm h0.2) h1.2)
  have hm : MeasurableSet (E 1) := ((C.measurable j)
    (Set.to_countable (D 1)).measurableSet).prod (measurableSet_singleton _)
  have hx (a : ZMod 2) :
      C.law.real (C.col j I ∩ E a) = C.weight j I * C.law.real (E a) := by
    have he : C.col j I ∩ E a =
        ((C.digit j ⁻¹' (I : Set ℕ)) ∩ (C.read j ⁻¹' D a)) ×ˢ ({a} : Set (ZMod 2)) := by
      ext p; simp [col,E,and_assoc]
    rw [he]
    unfold law E
    rw [measureReal_prod_prod,measureReal_prod_prod,C.digit_joint _ hi,mul_assoc]
  rw [h,Set.inter_union_distrib_left,measureReal_union (hd.mono
    Set.inter_subset_right Set.inter_subset_right) ((C.col_meas j I).inter hm),
    measureReal_union hd hm,hx,hx,mul_add]

theorem factor_lower {k j : ℕ} (hk : k ≤ j) {I : Finset ℕ} (hi : I ⊆ range (C.radix j))
    (A : Set (ℕ × ZMod 2)) :
    C.law.real (C.col j I ∩ (C.test k ⁻¹' A)) =
      C.weight j I * C.law.real (C.test k ⁻¹' A) := by
  obtain ⟨g,hg⟩ := C.test_exhausts.refines hk
  rw [hg]
  exact C.factor_col hi (g ⁻¹' A)
end Witness.Clock
end
end

/-! ## Witness.Asymptotic -/

/-! Uniform asymptotic independence, via approximation in symmetric difference. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
open scoped symmDiff Topology
variable {X : Type*} [MeasurableSpace X]

theorem set_distance (μ : Measure X) [IsFiniteMeasure μ] (A B : Set X) :
    |μ.real A - μ.real B| ≤ μ.real (A ∆ B) := by
  have h₁ : A ⊆ B ∪ (A ∆ B) := fun x hx => by
    by_cases hb : x ∈ B
    · exact Or.inl hb
    · exact Or.inr (Or.inl ⟨hx,hb⟩)

  have h₂ : B ⊆ A ∪ (A ∆ B) := fun x hx => by
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr (Or.inr ⟨hx,ha⟩)
  rw [abs_le]
  constructor <;> linarith [(measureReal_mono (μ := μ) h₁).trans (measureReal_union_le _ _),
    (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)]

theorem set_inter_distance (μ : Measure X) [IsFiniteMeasure μ] (A B D : Set X) :
    |μ.real (D ∩ A) - μ.real (D ∩ B)| ≤ μ.real (A ∆ B) := by
  apply (set_distance μ _ _).trans
  refine measureReal_mono ?_
  rintro x (⟨⟨hd,ha⟩,hb⟩|⟨⟨hd,hb⟩,ha⟩)
  · exact Or.inl ⟨ha,fun h => hb ⟨hd,h⟩⟩
  · exact Or.inr ⟨hb,fun h => ha ⟨hd,h⟩⟩

theorem Exhausts.approx {D : Type*} {q : ℕ → X → D} (hq : Exhausts q)
    (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (ha : MeasurableSet A)
    {δ : ℝ} (hd : 0 < δ) : ∃ j B, μ.real (A ∆ (q j ⁻¹' B)) < δ := by
  obtain ⟨_,⟨j,B,rfl⟩,_,h⟩ := (hq.dense μ).fin_meas_approx ha (measure_ne_top _ _) _ hd
  exact ⟨j,B,(ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp h⟩

theorem Clock.asymptotic (C : Clock X) {A : Set (X × ZMod 2)} (ha : MeasurableSet A)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in atTop, ∀ I ⊆ Finset.range (C.radix j),
      |C.law.real (C.col j I ∩ A) - C.weight j I * C.law.real A| < δ := by
  obtain ⟨k,D,h⟩ := C.test_exhausts.approx C.law ha (half_pos hd)
  filter_upwards [eventually_ge_atTop k] with j hj
  intro I hi
  let E := C.test k ⁻¹' D
  let W := C.col j I
  have h1 := (set_inter_distance C.law A E W).trans_lt h
  unfold E W at h1
  rw [abs_lt,C.factor_lower hj hi] at h1
  have h2 := (set_distance C.law A E).trans_lt h
  have h3 : |C.weight j I * (C.law.real A - C.law.real E)| < δ/2 := by
    rw [abs_mul,abs_of_nonneg (C.weight_range hi).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (C.weight_range hi).2) h2
  rw [abs_lt] at h3 ⊢
  unfold E at h3
  constructor <;> linarith
end Witness
end
end

/-! ## Witness.Blocks -/

/-! The block filter enforces simultaneous convergence for all
lags in a block and passes to the actual set of times. -/
section
noncomputable section
namespace Witness
open Filter Set
open scoped Topology

def blocks (T : ℕ → Tile) : Filter (ℕ × ℕ) :=
  comap Prod.fst atTop ⊓ principal {p | p.2 ∈ (T p.1).moves}

instance (T : ℕ → Tile) : (blocks T).IsCountablyGenerated := by
  unfold blocks
  infer_instance

variable {T : ℕ → Tile} {P : ℕ → ℕ}

theorem blocks_iff {p : ℕ × ℕ → Prop} :
    (∀ᶠ i in blocks T, p i) ↔ ∀ᶠ j in atTop, ∀ d ∈ (T j).moves, p (j,d) := by
  constructor
  · intro h
    obtain ⟨A,hA,hs⟩ := mem_comap.mp (mem_inf_principal.mp h)
    filter_upwards [hA] with j hj
    exact fun d hd => hs (a := (j,d)) hj hd
  · intro h
    exact mem_inf_principal.mpr (mem_comap.mpr
      ⟨_,h,fun i hi hd => hi i.2 hd⟩)

theorem blocks_fst (T : ℕ → Tile) : Tendsto Prod.fst (blocks T) atTop :=
  tendsto_comap.mono_left inf_le_left

def timeAt (P : ℕ → ℕ) (p : ℕ × ℕ) := atTime (P p.1*p.2)

theorem time_eventually {p : ZZ → Prop} (h : ∀ᶠ i in blocks T, p (timeAt P i)) :
    ∀ᶠ n in times (along T P), p n := by
  have hh : ∀ᶠ n in via (along T P), p (atTime n) := via_along (blocks_iff.mp h)
  obtain ⟨M,hM⟩ := via_iff.mp hh
  apply mem_inf_principal.mpr
  apply mem_cofinite.mpr
  refine ((finite_lt_nat M).image atTime).subset ?_
  intro g hg
  change ¬(g ∈ atTime '' along T P → p g) at hg
  obtain ⟨⟨n,hn,rfl⟩,hng⟩ := not_imp.mp hg
  exact ⟨n,lt_of_not_ge fun e => hng (hM n e hn),rfl⟩

theorem time_limit {Y : Type*} {l : Filter Y} {f : ZZ → Y}
    (h : Tendsto (fun i => f (timeAt P i)) (blocks T) l) :
    Tendsto f (times (along T P)) l :=
  fun _ hs => time_eventually (h hs)
end Witness
end
end

/-! ## Witness.MeasureLimit -/

/-! Passing from a.e. agreement to the weights in a weak operator limit. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
open scoped Topology
variable {X α : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

open scoped symmDiff

theorem law_limit {l : Filter α} [l.IsCountablyGenerated] {E F : α → Set X}
    (he : ∀ i, MeasurableSet (E i)) (hf : ∀ i, MeasurableSet (F i))
    (h : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ E i ↔ x ∈ F i)
    {b : ℝ} (ht : Tendsto (fun i => μ.real (F i)) l (𝓝 b)) :
    Tendsto (fun i => μ.real (E i)) l (𝓝 b) := by
  let D := fun i => E i ∆ F i
  have hm (i) : MeasurableSet (D i) := (he i).symmDiff (hf i)
  have hd : Tendsto (fun i => ∫ x, (D i).indicator (1 : X → ℝ) x ∂μ) l
      (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact .of_forall fun i => (measurable_one.indicator (hm i)).aestronglyMeasurable
    · exact .of_forall fun i => .of_forall fun x => by
        by_cases hx : x ∈ D i <;> simp [hx]
    · exact integrable_const _
    · filter_upwards [h] with x hx
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [hx] with i hi
      apply indicator_of_notMem
      change ¬ ((x ∈ E i ∧ x ∉ F i) ∨ x ∈ F i ∧ x ∉ E i)
      tauto
  simp_rw [integral_zero,integral_indicator_one (hm _)] at hd
  have hu : Tendsto (fun i => μ.real (E i) - μ.real (F i)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hd
    exact .of_forall fun i => by rw [Real.norm_eq_abs]; exact set_distance _ _ _
  simpa using hu.add ht

theorem Clock.column_limit (C : Clock X) {T : ℕ → Tile}
    {A : Set (X × ZMod 2)} (ha : MeasurableSet A)
    {I : ℕ × ℕ → Finset ℕ} (hi : ∀ p, I p ⊆ Finset.range (C.radix p.1))
    {a : ℝ} (ht : Tendsto (fun p => C.weight p.1 (I p)) (blocks T) (𝓝 a)) :
    Tendsto (fun p => C.law.real (C.col p.1 (I p) ∩ A)) (blocks T) (𝓝 (a * C.law.real A)) := by
  have h : Tendsto (fun p => C.law.real (C.col p.1 (I p) ∩ A)
      - C.weight p.1 (I p) * C.law.real A) (blocks T) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [(blocks_fst T).eventually (C.asymptotic ha hd)] with p hp
    rw [Real.dist_eq,sub_zero]
    exact hp _ (hi p)
  simpa using h.add (ht.mul_const (C.law.real A))

end Witness
end
end

/-! ## Witness.Pattern -/

/-! The three possible displacements, with no independence assumed
between a word and the choice of columns. -/
section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C) (T : ℕ → Tile)

def cells (z : ZZ) (p : ℕ × ℕ) :=
  (Finset.range (C.radix p.1)).filter fun i => (B.E p.1).error i p.2 = z

def part (z : ZZ) (p : ℕ × ℕ) := C.col p.1 (B.cells z p)

def Frequency (z : ZZ) (a : ℝ) : Prop :=
  Tendsto (fun p => C.weight p.1 (B.cells z p)) (blocks T) (𝓝 a)

structure Balanced : Prop where
  stay : B.Frequency T 1 (5/8)
  up : B.Frequency T step (3/16)
  down : B.Frequency T step⁻¹ (3/16)

theorem part_iff {z : ZZ} {p : ℕ × ℕ} {x : Point X} :
    x ∈ B.part z p ↔ (B.E p.1).error (C.digit p.1 x.1) p.2 = z := by
  change C.digit p.1 x.1 ∈ B.cells z p ↔ _
  simp [cells,C.digit_lt]

theorem part_meas (z : ZZ) (p : ℕ × ℕ) : MeasurableSet (B.part z p) :=
  C.col_meas _ _

theorem apart {a b : ZZ} (hab : a ≠ b) (p : ℕ × ℕ) :
    Disjoint (B.part a p) (B.part b p) :=
  disjoint_left.mpr fun _ h h' => hab ((B.part_iff.mp h).symm.trans (B.part_iff.mp h'))

theorem one_of_three (p : ℕ × ℕ) (x : Point X) :
    x ∈ B.part 1 p ∨ x ∈ B.part step p ∨ x ∈ B.part step⁻¹ p := by
  simp only [B.part_iff]
  have h := (B.E p.1).error_small (C.digit p.1 x.1) p.2
  let e := (B.E p.1).error (C.digit p.1 x.1) p.2
  change -1 ≤ e.toAdd ∧ e.toAdd ≤ 1 at h
  rcases (show e.toAdd = 0 ∨ e.toAdd = 1 ∨ e.toAdd = -1 by omega) with h'|h'|h'
  · exact Or.inl (Multiplicative.toAdd.injective h')
  · exact Or.inr (Or.inl (Multiplicative.toAdd.injective h'))
  · exact Or.inr (Or.inr (Multiplicative.toAdd.injective h'))

def combine (D : ZZ → Set (Point X)) (p : ℕ × ℕ) :=
  (B.part 1 p ∩ D 1) ∪ ((B.part step p ∩ D step) ∪ (B.part step⁻¹ p ∩ D step⁻¹))

theorem combine_meas {D : ZZ → Set (Point X)} (hd : ∀ z, MeasurableSet (D z)) (p) :
    MeasurableSet (B.combine D p) :=
  ((B.part_meas 1 p).inter (hd _)).union (((B.part_meas step p).inter (hd _)).union
    ((B.part_meas step⁻¹ p).inter (hd _)))

theorem in_combine {D : ZZ → Set (Point X)} {p : ℕ × ℕ} {x : Point X} :
    x ∈ B.combine D p ↔ x ∈ D ((B.E p.1).error (C.digit p.1 x.1) p.2) := by
  constructor
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩) <;> rwa [B.part_iff.mp ha]
  · intro hx
    rcases B.one_of_three p x with h|h|h <;> rw [B.part_iff.mp h] at hx
    · exact Or.inl ⟨h,hx⟩
    · exact Or.inr (Or.inl ⟨h,hx⟩)
    · exact Or.inr (Or.inr ⟨h,hx⟩)

end Witness.Tower.Plan
end
end

/-! ## Witness.Typical -/

/-! Pair tests on all non-boundary columns and on a selected stratum. -/
section
noncomputable section
namespace Witness.Random
open Finset Tower
variable {r : ℕ}

def indices (r d : ℕ) := Ico 1 (r-d)
def placement (w : Word r) : Offsets where
  e i := if i = 0 then 0 else (bit (read w i)).toNat
  small i := by
    split
    · decide
    · exact (show ∀ a : Bool, a.toNat ≤ 1 by decide) _
  first := by simp

def pairs (E : Offsets) (d : ℕ) (S : Finset ℕ) (a b : Bool) :=
  S.filter fun i => E.e i = a.toNat ∧ E.e (i+d) = b.toNat

theorem count (w : Word r) {d : ℕ} {S : Finset ℕ}
    (hs : S ⊆ indices r d) (a b : Bool) :
    total S (score r d a b) w =
      (pairs (placement w) d S a b).card - (S.card : ℝ)*(prob a*prob b) := by
  classical
  have he (i) (hi : i ∈ S) : score r d a b i w =
      (if (placement w).e i = a.toNat ∧ (placement w).e (i+d) = b.toNat then (1 : ℝ) else 0)
        - prob a*prob b := by
    have hp := (mem_Ico.mp (hs hi)).1
    have eq : ∀ a b : Bool, a.toNat = b.toNat ↔ a = b := by decide
    simp [placement,show i ≠ 0 by omega,score,test,eq]
  unfold total
  rw [sum_congr rfl he,sum_sub_distrib,← sum_filter]
  simp [pairs]

def Typical (E : Offsets) (r d : ℕ) (δ : ℝ) (S : Finset ℕ) : Prop :=
  ∀ a b, |((pairs E d S a b).card : ℝ) - S.card*(prob a*prob b)| < 2*δ*r

theorem typical {δ : ℝ} (hd : 0 < δ) (hr : 64 / δ^4 < (r : ℝ))
    (D : ℕ → Finset ℕ) (hs : ∀ d, D d ⊆ indices r d) :
    ∃ E : Offsets, ∀ d, 0 < d → d ≤ r →
      Typical E r d δ (indices r d) ∧ Typical E r d δ (D d) := by
  let A := fun d (t : Bool) => if t then D d else indices r d
  have ha (d) (t) : A d t ⊆ indices r d := by cases t <;> simp [A,hs]
  obtain ⟨w,hw⟩ := word_exists hd hr A (by
    intro d t i hi
    have h := (mem_Ico.mp (ha _ _ hi)).2
    omega)
  refine ⟨placement w,fun d h1 h2 => ?_⟩
  have he (t : Bool) : Typical (placement w) r d δ (A d t) := by
    intro a b
    rw [← count w (ha _ _)]
    have ht : total (A d t) (score r d a b) w =
        total (matching (A d t) d true) (score r d a b) w +
        total (matching (A d t) d false) (score r d a b) w := by
      unfold total matching
      simp only [decide_eq_true_eq,decide_eq_false_iff_not]
      rw [sum_filter_add_sum_filter_not]
    rw [ht]
    exact (abs_add_le _ _).trans_lt (by linarith [hw d h1 h2 t a b true,hw d h1 h2 t a b false])
  exact ⟨he false,he true⟩
end Witness.Random
end
end

/-! ## Witness.Aligned -/

/-! Two large classes with *the same* change in fiber label. -/
section
noncomputable section
namespace Witness.Tower
open Finset Random

def Aligned (E : Offsets) (T : Tile) (r d : ℕ) : Prop :=
  ∃ (θ : Bit) (I J : Finset ℕ), r ≤ 128*I.card ∧ r ≤ 128*J.card ∧
    (∀ i ∈ I, i+d < r ∧ T.color (i+d) - T.color i = θ ∧ E.e i = 0 ∧ E.e (i+d) = 0) ∧
    (∀ i ∈ J, i+d < r ∧ T.color (i+d) - T.color i = θ ∧ E.e i = 0 ∧ E.e (i+d) = 1)

theorem majority (T : Tile) (r d : ℕ) :
    ∃ (θ : Bit) (D : Finset ℕ), D ⊆ indices r d ∧
      (indices r d).card ≤ 2*D.card ∧ ∀ i ∈ D, T.color (i+d) - T.color i = θ := by
  let p := fun i => T.color (i+d) - T.color i = 0
  let A := indices r d
  let I := A.filter p
  let J := A.filter fun i => ¬ p i
  have he : I.card + J.card = A.card := card_filter_add_card_filter_not p
  by_cases h : A.card ≤ 2*I.card
  · exact ⟨0,I,filter_subset _ _,h,fun _ hi => (mem_filter.mp hi).2⟩
  · refine ⟨1,J,filter_subset _ _,show A.card ≤ 2*J.card by omega,?_⟩
    intro i hi
    exact (bit_cases _).resolve_left ((mem_filter.mp hi).2)

theorem aligned_of_typical {T : Tile} {r d : ℕ} {E : Offsets} {δ : ℝ}
    (hr : 12 ≤ r) (hd : d ≤ r/2+1) (he : δ ≤ 1/128)
    {θ : Bit} {D : Finset ℕ} (hs : D ⊆ indices r d)
    (hg : (indices r d).card ≤ 2*D.card) (hl : ∀ i ∈ D, T.color (i+d) - T.color i = θ)
    (ht : Typical E r d δ D) : Aligned E T r d := by
  have hD : (r : ℝ) ≤ 6*D.card := by
    have : r ≤ 6*D.card := by
      unfold indices at hg
      rw [Nat.card_Ico] at hg
      omega
    exact_mod_cast this

  have hm (b : Bool) : r ≤ 128*(pairs E d D false b).card := by
    have hh := (abs_lt.mp (ht false b)).1
    have hu := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) r)
    suffices (r : ℝ) ≤ 128*(pairs E d D false b).card by exact_mod_cast this
    cases b <;> norm_num [prob] at hh ⊢ <;> linarith
  have hh (b : Bool) (i) (hi : i ∈ pairs E d D false b) :
      i+d < r ∧ T.color (i+d) - T.color i = θ ∧ E.e i = 0 ∧ E.e (i+d) = b.toNat := by
    obtain ⟨hi,h1,h2⟩ := mem_filter.mp hi
    have := (mem_Ico.mp (hs hi)).2
    exact ⟨by omega,hl _ hi,h1,h2⟩
  exact ⟨θ,_,_,hm false,hm true,hh false,hh true⟩

theorem sampling {δ : ℝ} (hδ : 0 < δ) (he : δ ≤ 1/128)
    {r : ℕ} (hr : 12 ≤ r) (hl : 64 / δ^4 < (r : ℝ)) (T : Tile) :
    ∃ E : Offsets, ∀ d, 0 < d → d ≤ r/2+1 →
      Typical E r d δ (indices r d) ∧ Aligned E T r d := by
  choose θ D hs hg ht using majority T r
  obtain ⟨E,hE⟩ := typical hδ hl D hs
  refine ⟨E,fun d hd hu => ?_⟩
  have h := hE d hd (by omega)
  exact ⟨h.1,aligned_of_typical hr hu he (hs d) (hg d) (ht d) h.2⟩
end Witness.Tower
end
end

/-! ## Witness.Weights -/

/-! The endpoint and tail discarded by the pair tests do not
affect the three limiting weights. -/
section
noncomputable section
namespace Witness.Tower.Plan
open Finset Random
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C)

theorem weight_sum (p : ℕ × ℕ) :
    C.weight p.1 (B.cells 1 p) + C.weight p.1 (B.cells step p) +
      C.weight p.1 (B.cells step⁻¹ p) = 1 := by

  let r := C.radix p.1
  let t := fun i => (B.E p.1).error i p.2
  have hh (i : ℕ) : (if t i = 1 then (1 : ℕ) else 0) + (if t i = step then 1 else 0) +
      (if t i = step⁻¹ then 1 else 0) = 1 := by
    have h : -1 ≤ (t i).toAdd ∧ (t i).toAdd ≤ 1 := (B.E _).error_small _ _
    have hu : t i = 1 ∨ t i = step ∨ t i = step⁻¹ := by
      rcases (show (t i).toAdd = 0 ∨ (t i).toAdd = 1 ∨ (t i).toAdd = -1 by omega)
        with h'|h'|h'
      · exact Or.inl (Multiplicative.toAdd.injective h')
      · exact Or.inr (Or.inl (Multiplicative.toAdd.injective h'))
      · exact Or.inr (Or.inr (Multiplicative.toAdd.injective h'))
    rcases hu with e|e|e <;> rw [e] <;> decide
  have he := sum_congr (s₁ := range r) rfl (fun i _ => hh i)
  simp only [sum_add_distrib,← sum_filter,sum_const,card_range,smul_eq_mul,mul_one] at he
  unfold Clock.weight
  rw [← add_div,← add_div,div_eq_iff (Nat.cast_ne_zero.mpr (C.radix_pos _).ne'),one_mul]
  exact_mod_cast (show (B.cells 1 p).card + (B.cells step p).card +
    (B.cells step⁻¹ p).card = r from he)

theorem fraction {r d : ℕ} (hr : 0 < r) {δ α : ℝ} (hd : (d : ℝ)+1 ≤ α*r)
    {A : Finset ℕ} (ha : A ⊆ range r)
    (he : |((A ∩ indices r d).card : ℝ) - (indices r d).card*(3/16:ℝ)| < 2*δ*r) :
    |(A.card : ℝ)/r - 3/16| < 2*δ + α := by
  have hi : A ∪ indices r d ⊆ range r := union_subset ha (fun _ hu =>
    mem_range.mpr ((mem_Ico.mp hu).2.trans_le (Nat.sub_le _ _)))
  have hl : (↑(indices r d).card : ℝ) ≤ r := by
    exact_mod_cast (show (indices r d).card ≤ r by unfold indices; rw [Nat.card_Ico]; omega)
  have hL : (r : ℝ) ≤ (indices r d).card + (d+1:ℝ) := by
    exact_mod_cast (show r ≤ (indices r d).card + (d+1) by
      unfold indices; rw [Nat.card_Ico]; omega)
  have hm : (↑(A ∩ indices r d).card : ℝ) ≤ A.card :=
    Nat.cast_le.mpr (card_le_card inter_subset_left)
  have hM : (↑A.card : ℝ) + (indices r d).card ≤ r + (A ∩ indices r d).card := by
    exact_mod_cast (show A.card + (indices r d).card ≤ r + (A ∩ indices r d).card by
      rw [← card_union_add_card_inter]; exact Nat.add_le_add_right
        ((card_le_card hi).trans_eq (card_range _)) _)
  have hp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [abs_lt] at he ⊢
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hp]
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hp]
    linarith
end Witness.Tower.Plan
end
end

/-! ## Witness.Frequency -/

/-! Sampling gives the probabilities needed in (1.4), uniformly over lags. -/
section
noncomputable section
namespace Witness.Tower
open Finset Random Filter
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {C : Clock X} {T : ℕ → Tile} {B : Plan C}
    {ε : ℕ → ℝ} {η : ℝ}

def Irregular (B : Plan C) (T : ℕ → Tile) (ε : ℕ → ℝ) : Prop :=
  ∀ j, ∀ d, 0 < d → d ≤ C.radix j / 2 + 1 →
    Typical (B.E j) (C.radix j) d (min (ε j) (1/128)) (indices (C.radix j) d) ∧
    Aligned (B.E j) (T j) (C.radix j) d

theorem Irregular.side (h : Irregular B T ε) (hs : SpaceRoom C T ε η)
    (z : ZZ) (a b : Bool) (hz : ∀ (i j : ℕ), i ≤ 1 → j ≤ 1 →
      (Multiplicative.ofAdd ((j : ℤ)-i) = z ↔ i = a.toNat ∧ j = b.toNat))
    (hab : prob a * prob b = 3/16) : B.Frequency T z (3/16) := by
  have hl := hs.places.budget.sum.tendsto_atTop_zero
  refine Metric.tendsto_nhds.mpr fun δ hd => blocks_iff.mpr ?_
  filter_upwards [hl.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)),
    hl.eventually (gt_mem_nhds (show (0 : ℝ) < δ/3 by positivity))] with j hj hj'
  intro d hd'
  let r := C.radix j
  obtain ⟨hp,hu⟩ := (T j).small d hd'
  have hw : (d : ℝ)+1 < ε j * r :=
    lt_of_le_of_lt (by exact_mod_cast hu) (hs.places.room j)
  have hle : d ≤ r/2+1 := by
    have hn : (2 : ℝ)*d ≤ r := by
      linarith [mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg (α := ℝ) r)]
    have : 2*d ≤ r := by exact_mod_cast hn
    omega
  have he := (h j d hp hle).1 a b
  have eq : pairs (B.E j) d (indices r d) a b = B.cells z (j,d) ∩ indices r d := by
    ext i
    have h1 := hz _ _ ((B.E j).small i) ((B.E j).small (i+d))
    rw [mem_inter,Plan.cells,mem_filter,mem_range,pairs,mem_filter,indices,mem_Ico]
    change _ ↔ (i < r ∧ (B.E j).error i d = z) ∧ _
    rw [Offsets.error,h1]
    omega

  rw [hab,eq] at he
  rw [Real.dist_eq]
  exact lt_trans (Plan.fraction (C.radix_pos j) hw.le (filter_subset _ _) he)
    (by linarith [min_le_left (ε j) (1/128)])

theorem Irregular.balanced (h : Irregular B T ε) (hs : SpaceRoom C T ε η) :
    B.Balanced T := by
  have hp : B.Frequency T step (3/16) := h.side hs step false true (by
    intro i j hi hj
    change (Multiplicative.ofAdd _ = Multiplicative.ofAdd (1 : ℤ) ↔ i=0 ∧ j=1)
    rw [Multiplicative.ofAdd.injective.eq_iff]; omega) (by norm_num [prob])
  have hm : B.Frequency T step⁻¹ (3/16) := h.side hs step⁻¹ true false (by
    intro i j hi hj
    change (Multiplicative.ofAdd _ = Multiplicative.ofAdd (-1 : ℤ) ↔ i=1 ∧ j=0)
    rw [Multiplicative.ofAdd.injective.eq_iff]; omega) (by norm_num [prob])
  refine ⟨?_,hp,hm⟩
  unfold Plan.Frequency at *
  rw [show (5/8 : ℝ) = 1-3/16-3/16 by norm_num]
  apply ((tendsto_const_nhds.sub hp).sub hm).congr'
  refine .of_forall fun p => ?_
  dsimp only
  linarith [B.weight_sum p]
end Witness.Tower
end
end

/-! ## Witness.Weighted -/

/-! Weighted correlations of cylinder sets. -/
section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory Set
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {C : Clock X} {B : Plan C}
    {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem Frequency.part_limit {z : ZZ} {a : ℝ} (h : B.Frequency T z a)
    {A : Set (Point X)} (ha : MeasurableSet A) :
    Tendsto (fun p => C.law.real (B.part z p ∩ A)) (blocks T) (𝓝 (a*C.law.real A)) :=
  C.column_limit ha (I := B.cells z) (fun _ => Finset.filter_subset _ _) h

theorem Balanced.weighted (h : B.Balanced T) {D : ZZ → Set (Point X)}
    (hd : ∀ z, MeasurableSet (D z)) :
    Tendsto (fun p => C.law.real (B.combine D p)) (blocks T)
      (𝓝 (5/8*C.law.real (D 1) + (3/16*C.law.real (D step) + 3/16*C.law.real (D step⁻¹)))) := by
  apply ((h.stay.part_limit (hd _)).add
    ((h.up.part_limit (hd _)).add (h.down.part_limit (hd _)))).congr'

  refine .of_forall fun p => ?_
  dsimp only [combine]
  have he (a b : ZZ) (hne : a ≠ b) :
      Disjoint (B.part a p ∩ D a) (B.part b p ∩ D b) :=
    (B.apart hne p).mono inter_subset_left inter_subset_left
  have hm (a : ZZ) := (B.part_meas a p).inter (hd a)
  rw [measureReal_union (disjoint_union_right.mpr
    ⟨he 1 step (by decide),he 1 step⁻¹ (by decide)⟩) ((hm _).union (hm _)),
    measureReal_union (he step step⁻¹ (by decide)) (hm _)]

def short (B : Plan C) (T : ℕ → Tile) (z : ZZ) (p : Point X) :=
  swap ((B.system T).act z p)

theorem short_meas (B : Plan C) (T : ℕ → Tile) (z : ZZ) : Measurable (B.short T z) :=
  (B.swap_preserves T).measurable.comp ((B.system T).preserves z).measurable

theorem Balanced.events (h : B.Balanced T) (hs : SpaceRoom C T ε η)
    {A D : Set (Point X)} (ha : MeasurableSet A) (hd : D ∈ cylinders B.obs) :
    Tendsto (fun g => C.law.real (A ∩ (B.system T).act g ⁻¹' D))
      (times (along T C.P))
      (𝓝 (5/8*C.law.real (A ∩ B.short T 1 ⁻¹' D) +
        (3/16*C.law.real (A ∩ B.short T step ⁻¹' D) +
        3/16*C.law.real (A ∩ B.short T step⁻¹ ⁻¹' D)))) := by

  let E := fun z => A ∩ B.short T z ⁻¹' D
  have hm (z) : MeasurableSet (E z) :=
    ha.inter ((B.obs_exhausts.meas hd).preimage (B.short_meas _ _))
  apply time_limit
  refine law_limit (fun i => ha.inter ((B.obs_exhausts.meas hd).preimage
    ((B.system T).preserves (timeAt C.P i)).measurable))
    (B.combine_meas hm) ?_ (h.weighted hm)
  obtain ⟨k,L,rfl⟩ := hd
  have hb : ∀ᵐ p ∂C.law, B.regular p.1 ∧
      ∀ᶠ j in atTop, p.1 ∈ B.core 2 j ∧ p.1 ∈ C.good T j := B.good_both hs
  filter_upwards [hb] with p hp
  apply blocks_iff.mpr
  filter_upwards [eventually_ge_atTop k,hp.2] with j hj hg
  intro d hD
  rw [B.in_combine]
  change p ∈ A ∧ B.obs k (advance (B.system T) (C.P j*d) p) ∈ L ↔
    p ∈ A ∧ B.obs k (swap ((B.system T).act ((B.E j).error (C.digit j p.1) d) p)) ∈ L
  rw [B.compare T hj hp.1 hg.1 hg.2 hD]
end Witness.Tower.Plan
end
end

/-! ## Witness.WeakClosed -/

/-! Extending a weak operator limit off a generating family. -/
section
noncomputable section
namespace Witness
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

theorem point_limit_closed {H α : Type*} [NormedAddCommGroup H] {l : Filter α}
    {f : α → H → ℂ} {g : H → ℂ} {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ i x y, dist (f i x) (f i y) ≤ M * dist x y)
    (hg : Continuous g) :
    IsClosed {x | Tendsto (fun i => f i x) l (𝓝 (g x))} := by
  apply isClosed_of_closure_subset
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) _ h3
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hx (min δ (ε/3/(M+1))) (by positivity)
  have h1 := hd (x := y) (by rw [dist_comm]; exact (lt_min_iff.mp he).1)
  have h2 := (lt_div_iff₀ (by positivity : 0 < M+1)).mp (lt_min_iff.mp he).2
  filter_upwards [Metric.tendsto_nhds.mp hy _ h3] with i hi
  have ha := dist_triangle (f i x) (f i y) (g x)
  have hb := dist_triangle (f i y) (g y) (g x)
  linarith [hf i x y,(show 0 ≤ dist x y from dist_nonneg)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : Rep H) (V : H ≃ₗᵢ[ℂ] H) (S : Set ℕ)

def Corr (x y : H) := Tendsto (fun g => ⟪x,U g y⟫_ℂ) (times S)
    (𝓝 ⟪x,V (average U y)⟫_ℂ)

theorem average_cont : Continuous (average U) := by
  unfold average
  fun_prop

theorem corr_left (y : H) : IsClosed {x | Corr U V S x y} := by
  unfold Corr
  refine point_limit_closed (f := fun i x => ⟪x,U i y⟫_ℂ) (norm_nonneg y) ?_
    (continuous_id.inner continuous_const)
  intro i x x'
  rw [dist_eq_norm,← inner_sub_left,dist_eq_norm,mul_comm,← (U i).norm_map y]
  exact norm_inner_le_norm _ _

theorem corr_right (x : H) : IsClosed {y | Corr U V S x y} := by
  unfold Corr
  refine point_limit_closed (f := fun i y => ⟪x,U i y⟫_ℂ) (norm_nonneg x) ?_
    (continuous_const.inner (V.continuous.comp (average_cont U)))
  intro i y y'
  rw [dist_eq_norm,← inner_sub_right,← (U i).isometry.dist_eq y y',dist_eq_norm]
  exact norm_inner_le_norm _ _

theorem average_add (x y : H) : average U (x+y) = average U x + average U y := by
  simp only [average,map_add,smul_add]
  abel

theorem extend_corr {X D : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {q : ℕ → X → D} (hq : Exhausts q) (U : Rep (Lp ℂ 2 μ))
    (V : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) {S : Set ℕ}
    (h : ∀ A B (ha : A ∈ cylinders q) (hb : B ∈ cylinders q) (a b : ℂ),
      Corr U V S (indicatorConstLp 2 (hq.meas ha) (measure_ne_top _ _) a)
        (indicatorConstLp 2 (hq.meas hb) (measure_ne_top _ _) b)) :
    Equation14 U V S := by
  intro x y
  refine cylinder_induction hq (fun z => Corr U V S z y) ?_ ?_ (corr_left _ _ _ y) x
  · intro j B b
    refine cylinder_induction hq (Corr U V S _) ?_ ?_ (corr_right _ _ _ _) y
    · exact fun k A a => h _ _ ⟨j,B,rfl⟩ ⟨k,A,rfl⟩ b a
    · intro f g hf hg
      unfold Corr at *
      simp only [map_add,average_add,inner_add_right]
      exact hf.add hg
  · intro f g hf hg
    unfold Corr at *
    simp only [inner_add_left]
    exact hf.add hg

end Witness
end
end

/-! ## Witness.IndicatorCorr -/

/-! Complex Koopman coefficients on characteristic functions. -/
section
noncomputable section
namespace Witness
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology
variable {X : Type*} [MeasurableSpace X] {T : Dyn X}

abbrev testFn (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (h : MeasurableSet A) (a : ℂ) :=
  indicatorConstLp 2 h (measure_ne_top μ A) a

theorem inner_test {μ : Measure X} [IsFiniteMeasure μ] {A B : Set X}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (a b : ℂ) (f : Lp ℂ 2 μ)
    (hf : ⇑f =ᵐ[μ] B.indicator (fun _ => b)) :
    ⟪testFn μ ha a,f⟫_ℂ = μ.real (A ∩ B) • ⟪a,b⟫_ℂ := by
  have he : f = testFn μ hb b := Lp.ext (hf.trans indicatorConstLp_coeFn.symm)
  rw [he]
  exact L2.inner_indicatorConstLp_indicatorConstLp ha hb _ _ a b

theorem koop_test (T : Dyn X) {A : Set X} (ha : MeasurableSet A) (a : ℂ) (g : ZZ) :
    ⇑(T.koopmanRep g (testFn T.measure ha a)) =ᵐ[T.measure]
      (T.act g ⁻¹' A).indicator (fun _ => a) := by
  apply (koop_ae T g _).trans
  have h : ⇑(testFn T.measure ha a) =ᵐ[T.measure] A.indicator (fun _ => a) :=
    indicatorConstLp_coeFn
  exact (T.preserves g).quasiMeasurePreserving.ae_eq_comp h

namespace Tower.Plan
variable {C : Clock X} (B : Plan C) (T : ℕ → Tile)

theorem swap_all (g : ZZ) : Function.Commute ((B.system T).act g) swap := by
  intro p
  change (B.base.act g p.1, B.coc T g p.1 + (1+p.2)) =
    (B.base.act g p.1, 1+(B.coc T g p.1 + p.2))
  rw [add_left_comm]

def V := pull (B.swap_preserves T) swap_twice

theorem short_test {D : Set (Point X)} (hd : MeasurableSet D) (b : ℂ) (g : ZZ) :
    ⇑(B.V T ((B.system T).koopmanRep g (testFn (B.system T).measure hd b))) =ᵐ[(B.system T).measure]
      (B.short T g ⁻¹' D).indicator (fun _ => b) := by
  apply (pull_ae (B.swap_preserves T) swap_twice _).trans
  apply ((B.swap_preserves T).quasiMeasurePreserving.ae_eq_comp
    (koop_test (B.system T) hd b g)).trans
  refine .of_forall fun p => ?_
  change ((B.system T).act g ⁻¹' D).indicator (fun _ => b) (swap p) = _
  have h : ((B.system T).act g ⁻¹' D).indicator (fun _ => b) (swap p) =
      D.indicator (fun _ => b) ((B.system T).act g (swap p)) := rfl
  rw [h,B.swap_all T g p]
  rfl

theorem short_coeff {A D : Set (Point X)} (ha : MeasurableSet A)
    (hd : MeasurableSet D) (a b : ℂ) (g : ZZ) :
    ⟪testFn (B.system T).measure ha a,
      B.V T ((B.system T).koopmanRep g (testFn (B.system T).measure hd b))⟫_ℂ =
    C.law.real (A ∩ B.short T g ⁻¹' D) • ⟪a,b⟫_ℂ :=
  inner_test ha (hd.preimage (B.short_meas T g)) a b _ (B.short_test T hd b g)
end Tower.Plan
end Witness
end
end

/-! ## Witness.Equation -/

/-! Equation (1.4) from placement frequencies. -/
section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {C : Clock X} {B : Plan C}
  {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem Balanced.limit (h : B.Balanced T) (hs : SpaceRoom C T ε η) :
    Equation14 (B.system T).koopmanRep (B.V T) (along T C.P) := by
  refine extend_corr B.obs_exhausts _ _ ?_
  intro A D hA hD a b
  have ha := B.obs_exhausts.meas hA
  have hd := B.obs_exhausts.meas hD
  have ht := (h.events hs ha hD).smul_const (⟪a,b⟫_ℂ)
  have h0 := B.short_coeff T ha hd a b 1
  rw [map_one] at h0
  change ⟪_, B.V T (testFn (B.system T).measure hd b)⟫_ℂ = _ at h0
  unfold Corr average
  rw [map_add,map_smul,map_smul,map_add,inner_add_right,inner_smul_right,
      inner_smul_right,inner_add_right,h0,B.short_coeff T ha hd a b step,
      B.short_coeff T ha hd a b step⁻¹]

  convert ht using 2
  · rename_i g
    exact inner_test ha (hd.preimage ((B.system T).preserves g).measurable) a b _
      (koop_test (B.system T) hd b g)
  · simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring
end Witness.Tower.Plan
end
end

/-! ## Witness.Prepare -/

/-! All finite requests leave arbitrary additional growth available. -/
section
noncomputable section
namespace Witness.Tower
open Random Filter
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

structure Ready (C : Clock X) (T : ℕ → Tile) (ε : ℕ → ℝ) (η : ℝ) :
    Prop extends SpaceRoom C T ε η where
  copies : ∀ j, 12 * (T j).len ≤ C.radix j
  draws : ∀ j, (64 : ℝ) / (min (ε j) (1/128))^4 < C.radix j

theorem Ready.tall (h : Ready C T ε η) (j : ℕ) : 12 ≤ C.radix j :=
  (Nat.le_mul_of_pos_right 12 (show 0 < (T j).len from lt_of_lt_of_le
    (by decide) (T j).bound)).trans (h.copies j)

theorem Ready.realize (h : Ready C T ε η) :
    ∃ B : Plan C, Irregular B T ε ∧ B.Balanced T ∧
      Equation14 (B.system T).koopmanRep (B.V T) (along T C.P) := by
  have hp (j) := lt_min (h.places.budget.positive j) (show (0:ℝ)<1/128 by norm_num)
  choose E he using fun j =>
    sampling (hp j) (min_le_right _ _) (h.tall j) (h.draws j) (T j)
  let B := Plan.cuts C E
  have ht : Irregular B T ε := he
  have hb := ht.balanced h.toSpaceRoom
  exact ⟨B,ht,hb,hb.limit h.toSpaceRoom⟩

theorem allocate (C : Clock X) (he : Budget ε (η/8)) (ht : ∀ j, Accurate (T j) (ε j))
    (init : ℕ) (demand : ℕ → ℕ → ℕ) :
    ∃ u : ℕ → ℕ, ∃ hu : StrictMono u, Ready (C.select u hu) T ε η ∧
      init ≤ C.P (u 0) ∧ ∀ j, demand j (C.P (u j)) ≤ (C.select u hu).radix j := by
  choose a ha using fun j => exists_nat_gt (1 / ε j)
  choose b hb using fun j => exists_nat_gt (64 / (min (ε j) (1/128))^4)
  obtain ⟨u,hu,hp,h0,hr⟩ := C.placement he ht (max init (a 0))
    (fun j p => max (demand j p) (max (a (j+1)) (max (12*(T j).len) (b j))))
  let D := C.select u hu
  simp only [max_le_iff] at h0 hr
  have hd (j) : a j ≤ D.P j := by
    cases j with
    | zero => exact h0.2
    | succ j =>
      rw [← D.factor]
      exact (hr j).2.1.trans (Nat.le_mul_of_pos_left _ (D.positive j))
  have hle (j) : 1 / (D.P j : ℝ) ≤ ε j := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (D.positive j)),mul_comm]
    exact (div_le_iff₀ (he.positive j)).mp ((ha j).le.trans (Nat.cast_le.mpr (hd j)))
  have hpos (j) : 0 < 1 / (D.P j : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (D.positive j))

  have hsum := Summable.of_nonneg_of_le (fun j => (hpos j).le) hle he.sum
  exact ⟨u,hu,⟨⟨hp,hpos,hsum,(hsum.tsum_le_tsum hle he.sum).trans_lt he.total⟩,
    fun j => (hr j).2.2.1,fun j => (hb j).trans_le (Nat.cast_le.mpr (hr j).2.2.2)⟩,
    h0.1,fun j => (hr j).1⟩
end Witness.Tower
end
end

/-! ## Witness.AllocateAll -/

/-! One selection of periods for every witness. -/
section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology
open Tower
variable {X : Type*} [MeasurableSpace X] {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem allocate_all (C : Clock X) (he : Budget ε (η/8)) (ht : ∀ j, Accurate (T j) (ε j))
    {W : Words T ε} {α β : C1} (h : Resonant C.P W α β) :
    ∃ u : ℕ → ℕ, ∃ hu : StrictMono u, Ready (C.select u hu) T ε η ∧
      Nonempty (Score W (C.select u hu).P α β) := by
  choose a ha using fun j => exists_nat_gt (1 / ε j)
  choose b hb using fun j => exists_nat_gt (64 / (min (ε j) (1/128))^4)
  choose c hc using fun j => exists_nat_gt (((T j).len : ℝ) / ε j)
  let demand := fun j (_ : ℕ) => max (c j) (max (a (j+1)) (max (12*(T j).len) (b j)))
  obtain ⟨u,hu,h0,hr',hv⟩ := schedule h C.grows he.positive (a 0) demand
  let D := C.select u hu
  have hr (j) : demand j (D.P j) ≤ D.radix j :=
    (Nat.le_div_iff_mul_le (D.positive j)).mpr (hr' j)
  simp only [demand,max_le_iff] at hr
  have hd (j) : a j ≤ D.P j := by
    cases j with
    | zero => exact h0
    | succ j =>
      rw [← D.factor]
      exact (hr j).2.1.trans (Nat.le_mul_of_pos_left _ (D.positive j))
  have hle (j) : 1 / (D.P j : ℝ) ≤ ε j := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (D.positive j)),mul_comm]
    exact (div_le_iff₀ (he.positive j)).mp ((ha j).le.trans (Nat.cast_le.mpr (hd j)))
  have hpos (j) : 0 < 1 / (D.P j : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (D.positive j))

  have hsum := Summable.of_nonneg_of_le (fun j => (hpos j).le) hle he.sum
  have hp : Placed D T ε (η/8) := by
    refine ⟨he,ht,fun j => ?_⟩
    rw [mul_comm]
    exact (div_lt_iff₀ (he.positive j)).mp
      ((hc j).trans_le (Nat.cast_le.mpr (hr j).1))
  exact ⟨u,hu,⟨⟨hp,hpos,hsum,(hsum.tsum_le_tsum hle he.sum).trans_lt he.total⟩,
    fun j => (hr j).2.2.1,fun j => (hb j).trans_le (Nat.cast_le.mpr (hr j).2.2.2)⟩,
    hv⟩

end Witness.Torus
end
end

/-! ## Witness.FixedFlip -/

/-! The WOT identity forces fixed vectors to be even in the fiber. -/
section
noncomputable section
namespace Witness
open Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : Set ℕ} {U : Rep H} {V : H ≃ₗᵢ[ℂ] H} {x : H}

theorem average_fixed (h : U step x = x) : average U x = x := by
  have e : U step⁻¹ x = x := by
    calc
      _ = U step⁻¹ (U step x) := congrArg _ h.symm
      _ = U (step⁻¹ * step) x := by rw [map_mul]; rfl
      _ = x := by rw [inv_mul_cancel,map_one]; rfl
  rw [average,h,e,smul_add,← add_smul,← add_smul]
  norm_num

theorem Equation14.fixed (h : Equation14 U V S) (hs : UnboundedTimes S)
    (hx : U step x = x) : V x = x := by
  have _ := hs.neBot
  apply ext_inner_left ℂ
  intro y
  have ht := h y x
  rw [average_fixed hx] at ht
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  refine mem_of_superset (inter_mem_inf (univ_mem (f := cofinite))
    (mem_principal_self (atTime '' S))) ?_
  rintro _ ⟨_,n,_,rfl⟩
  have hu : U step x = (1 : ℂ) • x := by rwa [one_smul]
  simp only [Set.mem_ofPred_eq,powers_scalar hu,one_pow,one_smul]
end Witness
end
end

/-! ## Witness.FlatAligned -/

/-! Two successive phases of the periodic placement rule. -/
section
noncomputable section
namespace Witness.Tower
open Finset

theorem flat_aligned (T : Tile) (r : ℕ) (h : 12 * T.len ≤ r) :
    Aligned (flat T) T r T.len := by
  let L := T.len
  have hL : 0 < L := lt_of_lt_of_le (by decide) T.bound
  let q := r / (3*L)
  let I := grid (3*L) (range q) (range L)
  let J := I.image (· + L)
  have hc : I.card = q*L := by
    unfold I
    rw [grid_card (range_mono (show L ≤ 3*L by omega)),card_range,card_range]
  have hd : J.card = I.card := card_image_of_injective _ (add_left_injective L)
  have hk : r ≤ 128 * I.card := by
    have h₁ := Nat.mod_lt r (show 0 < 3*L by omega)
    have h₂ : r % (3 * L) + (3*L)*q = r := Nat.mod_add_div _ _
    rw [show 3*L*q = 3*(q*L) by ring] at h₂
    change 12 * L ≤ r at h
    omega
  have hm (i) (hi : i ∈ I) :
      i+L+L < r ∧ (flat T).e i = 0 ∧ (flat T).e (i+L) = 0 ∧ (flat T).e (i+L+L) = 1 := by
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb⟩ := mem_product.mp ha
    change a ∈ range q at ha
    have hb' : b < L := mem_range.mp hb
    dsimp only
    constructor
    · rw [add_assoc,add_assoc]
      exact (grid_bound (mem_range.mp ha) (show b+(L+L) < 3*L by omega)).trans_le
        (Nat.mul_div_le r (3*L))
    have he : (3*L*a+b)/L = 3*a := by
      rw [show 3*L*a = L*(3*a) by ring,Nat.mul_add_div hL,Nat.div_eq_of_lt hb',add_zero]
    simp only [flat,← show L = T.len from rfl,Nat.add_div_right _ hL,he]
    split_ifs <;> omega
  have he (i) : T.color (i+L) - T.color i = 0 := by simp [Tile.color,L]
  refine ⟨0,I,J,hk,by rwa [hd],?_,?_⟩
  · intro i hi
    obtain ⟨h₁,h₂,h₃,_⟩ := hm i hi
    exact ⟨(Nat.le_add_right _ _).trans_lt h₁,he i,h₂,h₃⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨h₁,_,h₂,h₃⟩ := hm i hi
    exact ⟨h₁,he _,h₂,h₃⟩
end Witness.Tower
end
end

/-! ## Witness.Joint -/

/-! A joint existence check, before imposing the two mixing conclusions. -/
section
noncomputable section
namespace Witness
open Mixing MeasureTheory Tower
universe v
variable {X : Type*} [MeasurableSpace X]

def HilbertGeneration (T : Dyn X) (S : Set ℕ) : Prop :=
  ∀ p ∈ freeUltrafilters ZZ, atTime '' S ∈ p → IsUGenerated T.koopmanRep {p}

def SingularToMixing (T : Dyn X) : Prop :=
  ∀ {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (W : Rep K), IsStronglyMixing W →
      ∀ μ ∈ maximalSpectralType T.koopmanZeroRep, ∀ ν ∈ maximalSpectralType W, μ ⟂ₘ ν

structure WeakFlip (T : Dyn X) (J : X → X) (S : Set ℕ) : Prop where
  preserves : MeasurePreserving J T.measure T.measure
  twice : Function.Involutive J
  commutes : Function.Commute (T.act step) J
  equation : Equation14 T.koopmanRep (pull preserves twice) S

theorem prepare_three (C : Clock X) {η : ℝ} (hη : 0 < η) :
    ∃ S : Set ℕ, Recurring S ∧ OdometerWitness C S η ∧
    (∃ U : Dyn (X × ZMod 2), FlipLimit U swap S ∧ ∃ A, Avoids U S η A) ∧
    (∃ V : Dyn (X × ZMod 2), WeakFlip V swap S ∧ HilbertGeneration V S ∧
      SingularToMixing.{v} V ∧ ∃ A, Avoids V S η A) := by

  obtain ⟨ε,he⟩ := budget_exists (show 0 < η/8 by positivity)
  obtain ⟨T,ht,hT⟩ := positive ε he.positive
  obtain ⟨u,hu,h,_,_⟩ := allocate C he ht 1 (fun _ _ => 1)
  let D := C.select u hu
  have hr := hT D.P D.positive D.grows
  have hp : Placed D T ε η := { h.places with
    budget := { he with total := he.total.trans (by linarith) } }
  obtain ⟨B,_,_,hw⟩ := h.realize
  refine ⟨_,hr,hp.odometer hr,
    ⟨_,flat_flip h.toSpaceRoom,(rigidPlan D T).avoids h.toSpaceRoom hη⟩,
    ⟨B.system T,⟨B.swap_preserves T,swap_twice,B.swap_commutes T,hw⟩,
      (fun _ h₁ h₂ => hw.generated h₁ h₂),?_,B.avoids h.toSpaceRoom hη⟩⟩
  intro K _ _ _ W hw'
  exact hw.singular (T := B.system T) hr.times W hw'
end Witness
end
end

/-! ## Witness.Old -/

/-! Old events may be specified modulo the null exceptional set.
Every restriction on the next column has the expected mass there. -/
section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {T : ℕ → Tile} {B : Plan C} {ε : ℕ → ℝ} {η : ℝ}

def Reads (B : Plan C) (j : ℕ) (f : Point X → ℂ) : Prop :=
  ∀ ⦃x y⦄, B.obs j x = B.obs j y → f x = f y

theorem Reads.higher {j k : ℕ} {f : Point X → ℂ} (hf : B.Reads j f)
    (hk : j ≤ k) : B.Reads k f := by
  intro x y h
  obtain ⟨hl,he⟩ := Prod.mk.inj h
  exact hf (Prod.ext (B.lower hk hl) he)

theorem reads_meas {j : ℕ} {f : Point X → ℂ} (hf : B.Reads j f) : Measurable f := by
  intro S _
  have h : f ⁻¹' S = B.obs j ⁻¹' (B.obs j '' (f ⁻¹' S)) := by
    ext x
    exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,he⟩ => by
      change f x ∈ S
      rw [← hf he]
      exact hy⟩
  exact B.obs_exhausts.meas ⟨j,_,h⟩

def Old (B : Plan C) (j : ℕ) (A : Set (Point X)) : Prop :=
  ∀ ⦃x y⦄, B.regular x.1 → B.regular y.1 → B.obs j x = B.obs j y → x ∈ A → y ∈ A

theorem ae_live (B : Plan C) (h : SpaceRoom C T ε η) :
    ∀ᵐ p ∂C.law, B.regular p.1 := (B.good_both h).mono fun _ h => h.1

theorem Old.mass {j : ℕ} {A : Set (Point X)} (ho : B.Old j A)
    (h : SpaceRoom C T ε η) {I : Finset ℕ} (hi : I ⊆ Finset.range (C.radix j)) :
    C.law.real (C.col j I ∩ A) = C.weight j I * C.law.real A := by
  let D := C.test j '' (A ∩ {p | B.regular p.1})
  have he : A =ᵐ[C.law] C.test j ⁻¹' D := by
    filter_upwards [B.ae_live h] with x hx

    apply propext
    constructor
    · exact fun ha => ⟨x,⟨ha,hx⟩,rfl⟩
    · rintro ⟨y,⟨hy,hr⟩,he⟩
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      exact ho hr hx (Prod.ext (congrArg (B.A j).read h1) h2) hy
  rw [measureReal_congr he]
  apply Eq.trans _ (C.factor_col hi D)
  exact measureReal_congr (he.mono fun _ e => propext (and_congr Iff.rfl (iff_of_eq e)))
end Witness.Tower.Plan
end
end

/-! ## Witness.Shadow -/

/-! Short representatives of a long displacement inside the source tower. -/
section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C) (T : ℕ → Tile)

def turn (θ : Bit) (p : Point X) := (p.1,θ+p.2)
def shadow (θ : Bit) (t : ℤ) (p : Point X) :=
  turn θ ((B.system T).act (Multiplicative.ofAdd t) p)

theorem shadow_preserves (θ : Bit) (t : ℤ) :
    MeasurePreserving (B.shadow T θ t) C.law C.law := by
  have hm : MeasurePreserving (turn θ) C.law C.law :=
    (MeasurePreserving.id C.R.measure).prod (measurePreserving_add_left coin θ)
  exact hm.comp ((B.system T).preserves _)

theorem shadow_step (θ : Bit) (t : ℤ) (p : Point X) :
    (B.system T).act step (B.shadow T θ t p) = B.shadow T θ (t+1) p := by
  have he : Multiplicative.ofAdd (t+1) = step * Multiplicative.ofAdd t := by
    rw [add_comm]; rfl
  rw [shadow,shadow,he,(B.system T).act_mul,Function.comp_apply]
  let y := (B.system T).act (Multiplicative.ofAdd t) p
  change (B.base.act step y.1,B.coc T step y.1 + (θ + y.2)) =
    (B.base.act step y.1,θ + (B.coc T step y.1 + y.2))
  rw [add_left_comm]

theorem shadow_live {p : Point X} (hp : B.regular p.1) (θ : Bit) (t : ℤ) :
    B.regular (B.shadow T θ t p).1 := live hp _

theorem shadow_view {p : Point X} {j k : ℕ} {t : ℤ} (θ : Bit) (hp : B.regular p.1)
    (hs : B.level j p.1 + 1 < C.P j) (ht : k+1 < C.P j)
    (he : (k : ℤ) = B.level j p.1 + t) :
    B.view T j (B.shadow T θ t p) = (k,(B.view T j p).2 + θ) := by
  have h := B.within T (p := p) (n := Multiplicative.ofAdd t) hp hs ht he
  have hturn (q : Point X) : B.view T j (turn θ q) =
      ((B.view T j q).1,(B.view T j q).2+θ) := by
    simp only [turn,view]
    congr 1
    abel
  rw [shadow,hturn,h]

def Source (j : ℕ) (t : ℤ) (p : Point X) : Prop :=
  B.level j p.1 + 1 < C.P j ∧ ∃ k : ℕ, k+2 < C.P j ∧ (k : ℤ) = B.level j p.1 + t

def Target (j : ℕ) (t : ℤ) : Set (Point X) :=
  {p | B.level j p.1 + 2 < C.P j ∧ ∃ l : ℕ, l+1 < C.P j ∧
    (B.level j p.1 : ℤ) = l+t}

theorem target_meas (j : ℕ) (t : ℤ) : MeasurableSet (B.Target j t) := by
  let S := {k : ℕ | k+2 < C.P j ∧ ∃ l : ℕ, l+1 < C.P j ∧ (k : ℤ) = l+t}
  exact ((B.meas j).comp measurable_fst) (Set.to_countable S).measurableSet

theorem to_source {p : Point X} {j : ℕ} {t : ℤ} {θ : Bit}
    (hp : B.regular p.1) (ht : B.shadow T θ t p ∈ B.Target j t) : B.Source j t p := by
  let y := B.shadow T θ t p
  obtain ⟨hs,l,hl,he⟩ := ht
  have hy : B.regular y.1 := B.shadow_live T hp θ t
  have hw := local_motion (n := (Multiplicative.ofAdd t)⁻¹) (j := j) hy
    (by change B.level j y.1 + 2 < _ at hs; omega)
    (by change 0 ≤ (B.level j y.1 : ℤ) + -t; change (B.level j y.1 : ℤ) = _ at he; omega)
    (by change (B.level j y.1 : ℤ) + -t + 1 < _; change (B.level j y.1 : ℤ) = _ at he; omega)
  have hv := hw.1
  change (B.level j (B.base.act (Multiplicative.ofAdd t)⁻¹
    (B.base.act (Multiplicative.ofAdd t) p.1)) : ℤ) = B.level j y.1 + -t at hv
  rw [undo] at hv
  change (B.level j y.1 : ℤ) = _ at he
  exact ⟨by omega,_,hs,by change (B.level j y.1 : ℤ) = _; omega⟩
end Witness.Tower.Plan
end
end

/-! ## Witness.Barrier -/

/-! Per-column comparison on an old event. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X]

def Bad (T : Dyn X) (f : X → ℂ) (g : ZZ) (z : ℂ) (δ : ℝ) :=
  {p | δ ≤ ‖f (T.act g p) - z * f p‖}

theorem bad_meas (T : Dyn X) {f : X → ℂ} (hf : Measurable f) (g : ZZ) (z : ℂ) (δ : ℝ) :
    MeasurableSet (Bad T f g z δ) :=
  measurableSet_le measurable_const
    (((hf.comp (T.preserves g).measurable).sub (measurable_const.mul hf)).norm)

namespace Tower.Plan
variable {C : Clock X} {B : Plan C} (T : ℕ → Tile)

def barrier (B : Plan C) (j : ℕ) (f : Point X → ℂ) (θ : Bit)
    (t : ℤ) (s : ℕ) (z : ℂ) (δ : ℝ) : Set (Point X) :=
  {p | B.Source j t p ∧ δ ≤ ‖f (B.shadow T θ (t+s) p) - z*f p‖}

variable {j s : ℕ} {f : Point X → ℂ}

theorem barrier_old (hf : B.Reads j f) (θ : Bit) (t : ℤ) (hs : s ≤ 1)
    (z : ℂ) (δ : ℝ) : B.Old j (B.barrier T j f θ t s z δ) := by
  intro x y hx hy he h
  obtain ⟨⟨ha,k,hk,heq⟩,hu⟩ := h
  obtain ⟨hl,he'⟩ := Prod.mk.inj he
  have hb := ha
  rw [hl] at hb
  refine ⟨⟨hb,k,hk,by rwa [← hl]⟩,?_⟩
  have heV : B.view T j x = B.view T j y := by
    simp only [view,hl,he',B.label_from_level T hl]
  have hm := B.shadow_view T (t := t+s) (k := k+s) θ hx ha (by omega) (by omega)
  have hm' := B.shadow_view T (t := t+s) (k := k+s) θ hy hb (by omega) (by omega)
  rw [heV] at hm
  rw [← hf he,← hf (B.sees T le_rfl (hm.trans hm'.symm))]
  exact hu

theorem barrier_subset (hf : B.Reads j f) {θ : Bit} {t : ℤ} {d n : ℕ} (hs : s ≤ 1)
    (he : (n : ℤ) = ((C.P j*d : ℕ) : ℤ)+t)
    {I : Finset ℕ} (hI : ∀ i ∈ I, i+d < C.radix j ∧
      (T j).color (i+d) - (T j).color i = θ ∧ (B.E j).e i = 0 ∧ (B.E j).e (i+d) = s)
    (z : ℂ) (δ : ℝ) {p : Point X} (hp : B.regular p.1)
    (h : p ∈ C.col j I ∩ B.barrier T j f θ t s z δ) :
    p ∈ Bad (B.system T) f (atTime n) z δ := by
  obtain ⟨hi,⟨ha,k,hk,hk'⟩,hu⟩ := h
  obtain ⟨h1,h2,h3,h4⟩ := hI (C.digit j p.1) hi
  have hb : k+s+1 < C.P j := by omega
  have hlong := B.offset T (n := n) hp ha hb h1 rfl (by omega)
  have hshort := B.shadow_view T (t := t+s) θ hp ha hb (by omega)
  rw [h2] at hlong
  have hEq := hf (B.sees T le_rfl (hlong.trans hshort.symm))
  change δ ≤ ‖f (advance (B.system T) n p) - z*f p‖
  rw [hEq]
  exact hu

theorem barrier_mass {ε : ℕ → ℝ} {η : ℝ} (hr : SpaceRoom C T ε η)
    (hf : B.Reads j f) {θ : Bit} {t : ℤ} {d n : ℕ} (hs : s ≤ 1)
    (he : (n : ℤ) = ((C.P j*d : ℕ) : ℤ)+t)
    {I : Finset ℕ} (hl : C.radix j ≤ 128*I.card)
    (hI : ∀ i ∈ I, i+d < C.radix j ∧
      (T j).color (i+d) - (T j).color i = θ ∧ (B.E j).e i = 0 ∧ (B.E j).e (i+d) = s)
    (z : ℂ) (δ : ℝ) :
    C.law.real (B.barrier T j f θ t s z δ) ≤ 128*C.law.real
      (Bad (B.system T) f (atTime n) z δ) := by
  let A := B.barrier T j f θ t s z δ
  have hi : I ⊆ Finset.range (C.radix j) := fun i h => Finset.mem_range.mpr
    (by have := (hI i h).1; omega)
  have hm : C.law.real (C.col j I ∩ A) ≤ C.law.real (Bad (B.system T) f (atTime n) z δ) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [B.ae_live hr] with p hp
    exact barrier_subset T hf hs he hI z δ hp
  rw [(barrier_old T hf θ t hs z δ).mass hr hi] at hm
  have hx : 1/128 ≤ C.weight j I := by
    rw [Clock.weight,le_div_iff₀ (Nat.cast_pos.mpr (C.radix_pos j))]
    linarith [show (C.radix j : ℝ) ≤ 128*I.card by exact_mod_cast hl]
  linarith [mul_le_mul_of_nonneg_right hx (measureReal_nonneg (μ := C.law) (s := A))]
end Tower.Plan
end Witness
end
end

/-! ## Witness.Target -/

/-! Two large aligned classes force adjacent profiles to agree. -/
section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem target_estimate (hr : SpaceRoom C T ε η)
    {j : ℕ} {f : Point X → ℂ} (hf : B.Reads j f)
    {t : ℤ} {d n : ℕ} (he : (n : ℤ) = ((C.P j*d : ℕ) : ℤ)+t)
    (ha : Aligned (B.E j) (T j) (C.radix j) d) (z : ℂ) (δ : ℝ) :
    C.law.real (B.Target j t ∩ Bad (B.system T) f step 1 (2*δ)) ≤
      256 * C.law.real (Bad (B.system T) f (atTime n) z δ) := by
  obtain ⟨θ,I,J,hI,hJ,hi,hj⟩ := ha
  let D := B.Target j t ∩ Bad (B.system T) f step 1 (2*δ)
  let A := fun s => B.barrier T j f θ t s z δ
  have hd : MeasurableSet D := (B.target_meas j t).inter (bad_meas _
    (reads_meas hf) _ _ _)
  have hu : C.law.real D ≤ C.law.real (A 0 ∪ A 1) := by
    rw [← (B.shadow_preserves T θ t).measureReal_preimage hd.nullMeasurableSet]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae

    filter_upwards [B.ae_live hr] with p hp
    rintro ⟨h1,h2⟩
    have hh := B.to_source T hp h1
    change 2*δ ≤ ‖f ((B.system T).act step (B.shadow T θ t p)) - 1*f (B.shadow T θ t p)‖ at h2
    rw [one_mul,B.shadow_step] at h2
    by_cases h0 : δ ≤ ‖f (B.shadow T θ t p)-z*f p‖
    · left
      exact ⟨hh,by simpa using h0⟩
    · right
      refine ⟨hh,?_⟩
      rw [Nat.cast_one]
      have hb := norm_sub_le_norm_sub_add_norm_sub
        (f (B.shadow T θ (t+1) p)) (z*f p) (f (B.shadow T θ t p))
      rw [norm_sub_rev (z*f p) (f (B.shadow T θ t p))] at hb
      linarith
  have h0 := barrier_mass T hr hf (s := 0) (by decide) he hI hi z δ
  have h1 := barrier_mass T hr hf (s := 1) (by decide) he hJ hj z δ
  apply le_trans (hu.trans (measureReal_union_le _ _))
  unfold A
  linarith
end Witness.Tower.Plan
end
end

/-! ## Witness.CoverTargets -/

/-! The two adjacent lags cover all but at most three levels. -/
section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

def boundary (q u : ℕ) : Finset ℕ := {q-1,q-2,u-1}

theorem boundary_mass (B : Plan C) {j u : ℕ} (hu : u < C.P j) :
    C.law.real {p | B.level j p.1 ∈ boundary (C.P j) u} ≤ 3/(C.P j : ℝ) := by
  let W := boundary (C.P j) u
  have h : W ⊆ Finset.range (C.P j) := by
    intro a ha
    simp only [W,boundary,Finset.mem_insert,Finset.mem_singleton] at ha
    exact Finset.mem_range.mpr (by omega)
  have hh : W.card ≤ 3 := by
    unfold W boundary
    apply le_trans (Finset.card_insert_le _ _)
    have hm := Finset.card_insert_le (C.P j-2) ({u-1} : Finset ℕ)
    rw [Finset.card_singleton] at hm
    omega

  have hp : MeasurePreserving Prod.fst C.law C.R.measure :=
    measurePreserving_fst (ν := coin)
  change C.law.real (Prod.fst ⁻¹' (B.level j ⁻¹' (W : Set ℕ))) ≤ _
  rw [hp.measureReal_preimage ((B.meas _) (Finset.finite_toSet W).measurableSet).nullMeasurableSet,
    B.mass _ _ h]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

theorem coverage (B : Plan C) {j u : ℕ} (hu : u < C.P j) (t : ℤ)
    (ht : u = 0 ∨ t = (u : ℤ)-C.P j) (p : Point X) :
    B.level j p.1 ∈ boundary (C.P j) u ∨ p ∈ B.Target j u ∨ p ∈ B.Target j t := by
  by_cases hp : B.level j p.1 ∈ boundary (C.P j) u
  · exact Or.inl hp
  right
  have hb := B.bound j p.1
  simp only [boundary,Finset.mem_insert,Finset.mem_singleton] at hp
  by_cases he : u ≤ B.level j p.1
  · left
    exact ⟨by omega,B.level j p.1-u,by omega,by omega⟩
  · right
    exact ⟨by omega,B.level j p.1+C.P j-u,by omega,by omega⟩

def AtLag (B : Plan C) (T : ℕ → Tile) (j n : ℕ) : Prop :=
  ∃ d u, u < C.P j ∧ n = C.P j*d+u ∧ Aligned (B.E j) (T j) (C.radix j) d ∧
    (u = 0 ∨ Aligned (B.E j) (T j) (C.radix j) (d+1))

theorem comparison (hr : SpaceRoom C T ε η) {f : Point X → ℂ} {j n : ℕ} (hf : B.Reads j f)
    (hn : B.AtLag T j n) (z : ℂ) (δ : ℝ) :
    C.law.real (Bad (B.system T) f step 1 (2*δ)) ≤ 3/(C.P j : ℝ) +
      512*C.law.real (Bad (B.system T) f (atTime n) z δ) := by
  obtain ⟨d,u,hu,he,h1,h2⟩ := hn
  let A := Bad (B.system T) f step 1 (2*δ)
  let D := Bad (B.system T) f (atTime n) z δ
  let F := fun t : ℤ => B.Target j t ∩ A
  let W := {p : Point X | B.level j p.1 ∈ boundary (C.P j) u}
  have hL : C.law.real (F u) ≤ 256*C.law.real D :=
    target_estimate hr hf (by omega) h1 z δ
  obtain ⟨t,ht,hR⟩ : ∃ t : ℤ, (u = 0 ∨ t = (u : ℤ)-C.P j) ∧ C.law.real (F t) ≤
      256*C.law.real D := by
    rcases h2 with h2|h2
    · exact ⟨u,Or.inl h2,hL⟩
    · refine ⟨(u : ℤ)-C.P j,Or.inr rfl,target_estimate hr hf ?_ h2 z δ⟩
      rw [Nat.mul_succ]; omega
  have hsub : A ⊆ W ∪ (F u ∪ F t) := by
    intro p hp
    rcases B.coverage hu t ht p with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h,hp⟩)
    · exact Or.inr (Or.inr ⟨h,hp⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have hw : C.law.real W ≤ 3/(C.P j : ℝ) := B.boundary_mass hu
  change _ ≤ _ + 512 * C.law.real D
  linarith [measureReal_union_le (μ := C.law) (F u) (F t)]
end Witness.Tower.Plan
end
end

/-! ## Witness.Profiles -/

/-! Approximation by finite tower profiles, together with representatives. -/
section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C)

def profiles : Submodule ℂ (Lp ℂ 2 C.law) where
  carrier := {x | ∃ (j : ℕ) (f : Point X → ℂ), B.Reads j f ∧ ⇑x =ᵐ[C.law] f}
  zero_mem' := ⟨0,0,fun _ _ _ => rfl,Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro x y ⟨j,f,hf,hx⟩ ⟨k,g,hg,hy⟩
    refine ⟨max j k,f+g,?_,(Lp.coeFn_add x y).trans (hx.add hy)⟩
    intro a b he
    simp only [Pi.add_apply,hf.higher (le_max_left j k) he,hg.higher (le_max_right j k) he]
  smul_mem' := by
    rintro c x ⟨j,f,hf,hx⟩
    refine ⟨j,c • f,?_,(Lp.coeFn_smul c x).trans ?_⟩
    · intro a b he
      simp only [Pi.smul_apply,hf he]
    · filter_upwards [hx] with a ha
      exact congrArg (c • ·) ha

theorem approximate (x : Lp ℂ 2 C.law) :
    ∃ (u : ℕ → Lp ℂ 2 C.law) (k : ℕ → ℕ) (f : ℕ → Point X → ℂ),
      Tendsto u atTop (𝓝 x) ∧ (∀ i, B.Reads (k i) (f i)) ∧ ∀ i, ⇑(u i) =ᵐ[C.law] f i := by
  have h : x ∈ B.profiles.topologicalClosure := by
    refine cylinder_induction B.obs_exhausts (fun y => y ∈ B.profiles.topologicalClosure)
      ?_ (fun _ _ => B.profiles.topologicalClosure.add_mem)
      B.profiles.isClosed_topologicalClosure x
    intro j D c
    apply B.profiles.le_topologicalClosure
    refine ⟨j,_,?_, indicatorConstLp_coeFn⟩
    intro a b he
    have hab : a ∈ B.obs j ⁻¹' D ↔ b ∈ B.obs j ⁻¹' D := by rw [mem_preimage,mem_preimage,he]
    by_cases ha : a ∈ B.obs j ⁻¹' D
    · rw [Set.indicator_of_mem ha,Set.indicator_of_mem (hab.mp ha)]
    · rw [Set.indicator_of_notMem ha,Set.indicator_of_notMem (mt hab.mpr ha)]
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show x ∈ closure (B.profiles : Set (Lp ℂ 2 C.law)) from h)
  change ∀ i, ∃ j f, B.Reads j f ∧ ⇑(u i) =ᵐ[C.law] f at hu
  choose k f hr he using hu
  exact ⟨u,k,f,ht,hr,he⟩
end Witness.Tower.Plan
end
end

/-! ## Witness.BadMeasure -/

/-! Convergence of the exceptional measures detects the zero limit. -/
section
noncomputable section
namespace Witness
open Filter MeasureTheory Set
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {T : Dyn X}

theorem bad_error (T : Dyn X) {x : Lp ℂ 2 T.measure} {f : X → ℂ}
    (hx : ⇑x =ᵐ[T.measure] f) (g : ZZ) (z : ℂ) :
    ⇑(T.koopmanRep g x - z • x) =ᵐ[T.measure] (fun a => f (T.act g a) - z * f a) := by
  filter_upwards [Lp.coeFn_sub (T.koopmanRep g x) (z • x), Lp.coeFn_smul z x,
    koop_ae T g x, hx, (T.preserves g).quasiMeasurePreserving.ae_eq_comp hx] with a ha hb hc hd he
  change x (T.act g a) = f (T.act g a) at he
  change T.koopmanRep g x a = x (T.act g a) at hc
  rw [ha]
  change T.koopmanRep g x a - (z • x) a = _
  rw [hb,hc,he,← hd]
  rfl

theorem bad_measure (T : Dyn X) {u : ℕ → Lp ℂ 2 T.measure} {f : ℕ → X → ℂ}
    (hu : ∀ i, ⇑(u i) =ᵐ[T.measure] f i) (g : ℕ → ZZ) (z : ℕ → ℂ) :
    TendstoInMeasure T.measure (fun i => ⇑(T.koopmanRep (g i) (u i) - z i • u i))
      atTop ⇑(0 : Lp ℂ 2 T.measure) ↔
    (∀ δ : ℝ, 0 < δ → Tendsto (fun i => T.measure.real (Bad T (f i) (g i) (z i) δ))
      atTop (𝓝 0)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  apply forall_congr'
  intro δ
  apply forall_congr'
  intro _
  apply tendsto_congr'
  refine .of_forall fun i => ?_
  apply measureReal_congr
  filter_upwards [bad_error T (hu i) (g i) (z i),Lp.coeFn_zero ℂ 2 T.measure] with a ha hb
  apply propext
  simp only [Bad,mem_ofPred_eq,ha,hb,Pi.zero_apply,sub_zero]
end Witness
end
end

/-! ## Witness.ChangeVector -/

/-! Approximate scalar returns survive a converging change of test vector. -/
section
noncomputable section
namespace Witness
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : Rep H} {x y : H} {z : ℂ}

theorem change_vec (U : Rep H) (g : ZZ) (x y : H) (hz : ‖z‖ = 1) :
    ‖U g y - z • y‖ ≤ 2*‖y-x‖ + ‖U g x - z • x‖ := by
  have h1 := dist_triangle (U g y) (U g x) (z • y)
  have h2 := dist_triangle (U g x) (z • x) (z • y)
  rw [(U g).isometry.dist_eq] at h1
  rw [dist_comm (z • x),dist_eq_norm (z • y),← smul_sub,norm_smul,hz] at h2
  simp only [dist_eq_norm] at h1 h2
  linarith

theorem tendsto_change {g : ℕ → ZZ} {z : ℕ → ℂ} {u : ℕ → H} {e : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0)) (hz : ∀ i, ‖z i‖ = 1)
    (h : ∀ i, ‖U (g i) x - z i • x‖ < e i) :
    Tendsto (fun i => U (g i) (u i) - z i • u i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu
  refine squeeze_zero (fun i => norm_nonneg _) (fun i =>
    (change_vec _ _ x (u i) (hz i)).trans (add_le_add_right (h i).le _)) ?_
  simpa using (hu.const_mul 2).add he
end Witness
end
end

/-! ## Witness.Invariance -/

/-! Approximate scalar returns across arbitrarily high aligned stages
force exact invariance. There is no assumption on the modulus of
continuity or distribution of the limiting vector. -/
section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

def towerU (B : Plan C) (T : ℕ → Tile) : Rep (Lp ℂ 2 C.law) :=
  (B.system T).koopmanRep

def ReturnsAtLags (B : Plan C) (T : ℕ → Tile) (x : Lp ℂ 2 C.law) : Prop :=
  ∀ (k : ℕ) (e : ℝ), 0 < e → ∃ j n z, k ≤ j ∧ B.AtLag T j n ∧ ‖z‖ = 1 ∧
     ‖B.towerU T (atTime n) x - (z : ℂ) • x‖ < e

theorem invariant (hr : SpaceRoom C T ε η) {x : Lp ℂ 2 C.law}
    (hx : B.ReturnsAtLags T x) : B.towerU T step x = x := by
  let U := B.towerU T
  obtain ⟨u,k,f,hu,hf,he⟩ := B.approximate x
  choose j n z hj hlag hz hb using fun i =>
    hx (max i (k i)) _ (hr.heights.positive i)
  have hjt : Tendsto j atTop atTop :=
    tendsto_atTop_mono (fun i => (le_max_left _ _).trans (hj i)) tendsto_id
  have ht := tendsto_change hu hr.heights.sum.tendsto_atTop_zero hz
    (U := U) (g := fun i => atTime (n i)) hb
  have ha := (bad_measure (B.system T) he (fun i => atTime (n i)) z).mp
    (tendstoInMeasure_of_tendsto_Lp ht)
  have hs : Tendsto (fun i => U step (u i) - (1 : ℂ) • (u i)) atTop (𝓝 (U step x - x)) := by
    simp only [one_smul]
    exact (((U step).continuous.tendsto _).comp hu).sub hu
  apply sub_eq_zero.mp
  apply Lp.ext
  refine tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hs) ?_
  refine (bad_measure (B.system T) he (fun _ => step) (fun _ => 1)).mpr ?_
  intro δ hd
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_)
    (show Tendsto (fun i => 3/(C.P (j i) : ℝ) + 512*(B.system T).measure.real
      (Bad (B.system T) (f i) (atTime (n i)) (z i) (δ/2))) atTop (𝓝 0) from ?_)
  · have h := comparison hr ((hf i).higher (le_max_right _ _ |>.trans (hj i)))
      (hlag i) (z i) (δ/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    exact h
  · simpa only [Function.comp_def,mul_one_div,mul_zero,add_zero] using
      ((hr.heights.sum.tendsto_atTop_zero.comp hjt).const_mul 3).add
      ((ha _ (half_pos hd)).const_mul 512)
end Witness.Tower.Plan
end
end

/-! ## Witness.Stages -/

/-! Locating the comparison times for the two different placements. -/
section
noncomputable section
namespace Witness.Tower
open Filter MeasureTheory
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem flat_invariant (hr : Ready C T ε η) {x : Lp ℂ 2 C.law}
    (hx : Eigen ((rigidPlan C T).towerU T) x) :
    (rigidPlan C T).towerU T step x = x := by
  apply Plan.invariant hr.toSpaceRoom
  intro k e he
  obtain ⟨z,hz,h⟩ := hx
  let n := C.P k * (T k).len
  refine ⟨k,n,z^n,le_rfl,⟨_,0,C.positive k,rfl,flat_aligned _ _ (hr.copies k),
    Or.inl rfl⟩,by rw [norm_pow,hz,one_pow],?_⟩
  rwa [powers_scalar h,sub_self,norm_zero]

theorem locate (C : Clock X) {k n : ℕ} (hn : C.P k ≤ n) :
    ∃ j ≥ k, C.P j ≤ n ∧ n < C.P (j+1) := by
  have ex : ∃ j : ℕ, k ≤ j ∧ n < C.P (j+1) := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp (C.grows.eventually (eventually_gt_atTop n))
    exact ⟨max k m,le_max_left _ _,hm _ (by omega)⟩
  obtain ⟨ha,hb⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,ha,?_,hb⟩
  by_cases he : Nat.find ex = k
  · rwa [he]
  by_contra! h
  exact Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
    ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]⟩

theorem Irregular.lag (hi : Irregular B T ε) {j n : ℕ} (h1 : C.P j ≤ n)
    (h2 : 2*n ≤ C.P (j+1)) : B.AtLag T j n := by
  let d := n/C.P j
  have hp := C.positive j
  have hd : 0 < d := Nat.div_pos h1 hp
  have hu : 2*d ≤ C.radix j := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,mul_comm (C.P j),mul_assoc,C.factor]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_div_le n (C.P j))).trans h2
  exact ⟨d,n%C.P j,Nat.mod_lt n hp,(Nat.div_add_mod n (C.P j)).symm,
    (hi j d hd (by omega)).2,Or.inr (hi j (d+1) (by omega) (by omega)).2⟩

theorem Irregular.choose_lag (hi : Irregular B T ε) (hr : Ready C T ε η)
    {k n : ℕ} (hn : C.P k ≤ n) : ∃ j ≥ k, B.AtLag T j n ∨ B.AtLag T j (2*n) := by
  obtain ⟨j,hj,h1,h2⟩ := locate C hn
  by_cases hh : 2*n ≤ C.P (j+1)
  · exact ⟨j,hj,Or.inl (hi.lag h1 hh)⟩
  refine ⟨j+1,by omega,Or.inr (hi.lag (by omega) ?_)⟩
  have hh' := Nat.mul_le_mul_left (C.P (j+1)) (hr.tall (j+1))
  rw [C.factor] at hh'
  omega
end Witness.Tower
end
end

/-! ## Witness.Returning -/

/-! The irregular placement rules out all non-invariant rigid vectors. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Returns (U : Rep H) (x : H) : Prop :=
  ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ Tendsto (fun i => U (atTime (m i)) x) atTop (𝓝 x)

theorem double_error (U : Rep H) (x : H) (n : ℕ) :
    ‖U (atTime (2*n)) x - x‖ ≤ 2*‖U (atTime n) x - x‖ := by
  rw [two_mul,atTime_add,map_mul]
  let v := U (atTime n)
  have h := dist_triangle (v (v x)) (v x) x
  rw [v.isometry.dist_eq,← two_mul,dist_eq_norm,dist_eq_norm] at h
  exact h

namespace Tower
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem Irregular.invariant (hi : Irregular B T ε) (hr : Ready C T ε η)
    {x : Lp ℂ 2 C.law} (hx : Returns (B.towerU T) x) : B.towerU T step x = x := by
  apply Plan.invariant hr.toSpaceRoom
  intro k e he
  obtain ⟨m,hm,ht⟩ := hx
  obtain ⟨i,hi₁,hi₂⟩ := ((hm.eventually (eventually_ge_atTop (C.P k))).and
    (Metric.tendsto_nhds.mp ht _ (half_pos he))).exists
  rw [dist_eq_norm] at hi₂
  obtain ⟨j,hj,hj'|hj'⟩ := hi.choose_lag hr hi₁
  · refine ⟨j,m i,1,hj,hj',norm_one,?_⟩
    rw [one_smul]
    exact hi₂.trans (half_lt_self he)
  · refine ⟨j,2*m i,1,hj,hj',norm_one,?_⟩
    rw [one_smul]
    exact (double_error _ _ _).trans_lt (by linarith)
end Tower
end Witness
end
end

/-! ## Witness.LevelMass -/

/-! An invariant event has the same mass on every non-reserve level. -/
section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ} {A : Set X}

def slice (B : Plan C) (j a : ℕ) := {x | B.level j x = a}
theorem slice_meas (B : Plan C) (j a : ℕ) : MeasurableSet (B.slice j a) :=
  measurableSet_eq_fun (B.meas j) measurable_const

theorem step_slice (hr : SpaceRoom C T ε η) {j i : ℕ} (hi : i+2 < C.P j) :
    B.base.act step ⁻¹' B.slice j (i+1) =ᵐ[C.R.measure] B.slice j i := by
  filter_upwards [B.ae_regular hr.heights] with x hx
  apply propext
  change B.level j (B.base.act step x) = i+1 ↔ B.level j x = i
  constructor
  · intro h
    have hm : (step⁻¹).toAdd = -1 := rfl
    have he := (local_motion (n := step⁻¹) (j := j) (live hx step)
      (by omega) (by omega) (by omega)).1
    rw [undo] at he
    omega
  · intro h
    have hm : step.toAdd = 1 := rfl
    have he := (local_motion (n := step) (j := j) hx (by omega) (by omega) (by omega)).1
    omega

theorem slice_mass (hr : SpaceRoom C T ε η) (ha : MeasurableSet A)
    (hh : B.base.act step ⁻¹' A = A) {j i : ℕ} (hi : i+1 < C.P j) :
    C.R.measure.real (A ∩ B.slice j i) = C.R.measure.real (A ∩ B.slice j 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp : MeasurePreserving (B.base.act step) C.R.measure C.R.measure := B.base.preserves _
    rw [← hp.measureReal_preimage (ha.inter (B.slice_meas j (i+1))).nullMeasurableSet,
        preimage_inter,hh,← ih (by omega)]
    exact measureReal_congr ((step_slice (B := B) hr hi).mono fun _ e =>
      propext (and_congr Iff.rfl (iff_of_eq e)))

theorem slices_mass (hr : SpaceRoom C T ε η) (ha : MeasurableSet A)
    (hh : B.base.act step ⁻¹' A = A) (j : ℕ) (D : Finset ℕ)
    (hd : D ⊆ Finset.range (C.P j-1)) :
    C.R.measure.real (A ∩ (B.level j ⁻¹' (D : Set ℕ))) =
      D.card * C.R.measure.real (A ∩ B.slice j 0) := by
  have h : A ∩ (B.level j ⁻¹' (D : Set ℕ)) = ⋃ i ∈ D, A ∩ B.slice j i := by
    ext; simp [slice]
  have hm : ∀ i ∈ D, C.R.measure.real (A ∩ B.slice j i) =
      C.R.measure.real (A ∩ B.slice j 0) := by
    intro i hi
    have := Finset.mem_range.mp (hd hi)
    exact slice_mass hr ha hh (by omega)
  rw [h,measureReal_biUnion_finset]
  · rw [Finset.sum_congr rfl hm,Finset.sum_const,nsmul_eq_mul]
  · intro i _ k _ hne
    exact disjoint_left.mpr fun x hi hk => hne (Eq.trans (Eq.symm hi.2) hk.2)
  · exact fun i _ => ha.inter (B.slice_meas _ _)
end Witness.Tower.Plan
end
end

/-! ## Witness.Independent -/

/-! Independence of an invariant event from every generating cylinder. -/
section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ} {A : Set X}


theorem zero_bound (hr : SpaceRoom C T ε η) (ha : MeasurableSet A)
    (hh : B.base.act step ⁻¹' A = A) (j : ℕ) :
    C.P j * C.R.measure.real (A ∩ B.slice j 0) ≤ C.R.measure.real A + 1/(C.P j : ℝ) := by
  have hm := slices_mass hr ha hh j (Finset.range (C.P j-1)) (by rfl)
  have hp := C.positive j
  rw [Finset.card_range,Nat.cast_sub hp,Nat.cast_one] at hm
  have h1 := measureReal_mono (μ := C.R.measure) (inter_subset_left (s := A)
    (t := B.level j ⁻¹' ((Finset.range (C.P j-1)) : Set ℕ)))
  have h2 := (measureReal_mono (μ := C.R.measure)
    (inter_subset_right (s := A) (t := B.slice j 0))).trans_eq (B.point j 0 hp)
  linarith

theorem invariant_bound (hr : SpaceRoom C T ε η) (ha : MeasurableSet A)
    (hh : B.base.act step ⁻¹' A = A) (j : ℕ) (D : Set ℕ) :
    C.R.measure.real (A ∩ (B.level j ⁻¹' D)) ≤
      C.R.measure.real (B.level j ⁻¹' D) * C.R.measure.real A + 2/(C.P j : ℝ) := by
  classical
  let I := (Finset.range (C.P j-1)).filter (· ∈ D)
  let F := B.level j ⁻¹' (I : Set ℕ)
  let G := B.level j ⁻¹' D
  have hp := C.positive j
  have hs : I ⊆ Finset.range (C.P j-1) := Finset.filter_subset _ _
  have hi : F ⊆ G := by
    intro x hx
    change B.level j x ∈ I at hx
    change B.level j x ∈ D
    exact (Finset.mem_filter.mp hx).2
  have hn : A ∩ G ⊆ (A ∩ F) ∪ B.slice j (C.P j-1) := by
    rintro x ⟨hx,hg⟩
    have := B.bound j x
    by_cases hy : B.level j x = C.P j-1
    · exact Or.inr hy
    exact Or.inl ⟨hx,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hg⟩⟩
  have he : C.R.measure.real (A ∩ F) =
      C.R.measure.real F * (C.P j * C.R.measure.real (A ∩ B.slice j 0)) := by
    unfold F
    rw [slices_mass hr ha hh j I hs,B.mass j I (hs.trans (Finset.range_mono (by omega))),
      ← mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  have h1 := (measureReal_mono (μ := C.R.measure) hn).trans (measureReal_union_le _ _)
  have h2 := mul_le_mul_of_nonneg_left (zero_bound hr ha hh j)
    (measureReal_nonneg (μ := C.R.measure) (s := F))
  have h3 := mul_le_mul_of_nonneg_right (measureReal_mono (μ := C.R.measure) hi)
    (measureReal_nonneg (μ := C.R.measure) (s := A))
  have h4 := mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 1/C.P j)
    (measureReal_le_one (μ := C.R.measure) (s := F))
  have h5 : C.R.measure.real (B.slice j (C.P j-1)) = 1/(C.P j : ℝ) :=
    B.point _ _ (by omega)
  change C.R.measure.real (A ∩ G) ≤ C.R.measure.real G * _ + _
  rw [show 2/(C.P j : ℝ) = 2*(1/C.P j) by rw [mul_one_div]]
  rw [mul_add] at h2
  linarith
end Witness.Tower.Plan
end
end

/-! ## Witness.BaseErgodic -/

/-! Every tower base is ergodic. -/
section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
open scoped Topology symmDiff
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ} {A : Set X}


theorem invariant_trivial (hr : SpaceRoom C T ε η) (ha : MeasurableSet A)
    (hh : B.base.act step ⁻¹' A = A) :
    C.R.measure.real A ≤ C.R.measure.real A * C.R.measure.real A := by
  by_contra! h
  let d := (C.R.measure.real A - C.R.measure.real A * C.R.measure.real A)/4
  have hd : 0 < d := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨k,D,he⟩ := B.exhausts.approx C.R.measure ha hd
  obtain ⟨j,hj,hq⟩ := ((eventually_ge_atTop k).and
    (hr.heights.sum.tendsto_atTop_zero.eventually (gt_mem_nhds hd))).exists
  obtain ⟨u,hu⟩ := B.exhausts.refines hj
  have hm := invariant_bound hr ha hh j (u ⁻¹' D)
  rw [← preimage_comp,← hu,← mul_one_div (2:ℝ)] at hm
  let F := B.level k ⁻¹' D
  have h1 := (abs_lt.mp ((set_inter_distance C.R.measure A F A).trans_lt he)).2
  rw [inter_self] at h1
  have h2 := (abs_lt.mp ((set_distance C.R.measure A F).trans_lt he)).1
  have h3 := mul_le_mul_of_nonneg_right h2.le
    (measureReal_nonneg (μ := C.R.measure) (s := A))
  have h4 := mul_le_of_le_one_right hd.le (measureReal_le_one (μ := C.R.measure) (s := A))
  change 1/(C.P j : ℝ) < d at hq
  unfold F at *
  unfold d at *
  linarith

theorem base_ergodic (B : Plan C) (hr : SpaceRoom C T ε η) :
    Ergodic (B.base.act step) C.R.measure := by
  refine Ergodic.of_preimage_eq (B.base.preserves _) ?_
  intro A ha hh
  rw [eventuallyEmptyOrUniv_iff',ae_eq_empty,ae_eq_univ]
  have hu := invariant_trivial hr ha hh
  have h : C.R.measure.real A * C.R.measure.real Aᶜ = 0 := by
    refine le_antisymm ?_ (mul_nonneg measureReal_nonneg measureReal_nonneg)
    rw [measureReal_compl ha,probReal_univ]
    linarith
  exact (mul_eq_zero.mp h).imp (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
end Witness.Tower.Plan
end
end

/-! ## Witness.Descend -/

/-! Joint invariance under the action and fiber flip gives constancy. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter
variable {X : Type*} [MeasurableSpace X]

def WeaklyMixing (T : Dyn X) : Prop :=
  ∀ f, Eigen T.koopmanRep f → ∃ c : ℂ, ∀ᵐ x ∂T.measure, f x = c

def MildlyMixing (T : Dyn X) : Prop :=
  ∀ f, Returns T.koopmanRep f → ∃ c : ℂ, ∀ᵐ x ∂T.measure, f x = c

namespace Tower.Plan
variable {C : Clock X} {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem constant (hr : SpaceRoom C T ε η) {f : Lp ℂ 2 C.law}
    (h1 : B.towerU T step f = f) (h2 : B.V T f = f) :
    ∃ c : ℂ, ∀ᵐ x ∂C.law, f x = c := by
  let b := fun x : X => f (x,0)
  have hm : Measurable b :=
    (Lp.stronglyMeasurable f).measurable.comp (measurable_id.prodMk measurable_const)
  have hf : ⇑f =ᵐ[C.law] b ∘ Prod.fst := by
    have e := pull_ae (swap_measure C.R.measure) swap_twice f
    change pull (swap_measure C.R.measure) swap_twice f = f at h2
    rw [h2] at e
    exact depends e.symm
  have e : ⇑f ∘ (B.system T).act step =ᵐ[C.law] ⇑f := by
    have h := koop_ae (B.system T) step f
    change (B.system T).koopmanRep step f = f at h1
    rw [h1] at h
    exact h.symm
  have hb : b ∘ B.base.act step =ᵐ[C.R.measure] b := by
    have hu : (b ∘ Prod.fst) ∘ (B.system T).act step =ᵐ[C.law] b ∘ Prod.fst :=
      (((B.system T).preserves step).quasiMeasurePreserving.ae_eq_comp hf).symm.trans
        (e.trans hf)
    filter_upwards [Measure.ae_ae_of_ae_prod hu] with x hx
    exact coin_ae hx 0
  obtain ⟨c,hc⟩ := (B.base_ergodic hr).ae_eq_const_of_ae_eq_comp_ae hm.aestronglyMeasurable hb
  have hp : MeasurePreserving Prod.fst C.law C.R.measure := measurePreserving_fst (ν := coin)
  exact ⟨c,hf.trans (hp.quasiMeasurePreserving.ae_eq_comp hc)⟩
end Tower.Plan
end Witness
end
end

/-! ## Witness.Mixing -/

/-! The two mixing conclusions, in the exact vector formulations of
Theorem A. -/
section
noncomputable section
namespace Witness.Tower
open MeasureTheory Filter
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem Ready.weak (h : Ready C T ε η) (hr : Recurring (along T C.P)) :
    WeaklyMixing ((rigidPlan C T).system T) := by
  intro f hf
  exact Plan.constant (B := rigidPlan C T) h.toSpaceRoom
    (flat_invariant h hf) ((flat_flip h.toSpaceRoom).strong.fixed hr.colors hf)

theorem Irregular.mild (hi : Irregular B T ε) (h : Ready C T ε η)
    (hr : Recurring (along T C.P))
    (hw : Equation14 (B.system T).koopmanRep (B.V T) (along T C.P)) :
    MildlyMixing (B.system T) := by
  intro f hf
  have he := hi.invariant h hf
  exact Plan.constant (B := B) h.toSpaceRoom he (hw.fixed hr.times he)
end Witness.Tower
end
end

/-! ## Witness.Three -/

/-! Three witnesses and the positive theorem for one and the same
set. The independent period demands of the analytic construction may
still be imposed. -/
section
noncomputable section
namespace Witness
open Mixing MeasureTheory Tower
universe v
variable {X : Type*} [MeasurableSpace X]

def RigidWitness (X : Type*) [MeasurableSpace X] (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ U : Dyn (X × ZMod 2), WeaklyMixing U ∧ FlipLimit U swap S ∧ ∃ A, Avoids U S η A

def MildWitness (X : Type*) [MeasurableSpace X] (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ V : Dyn (X × ZMod 2), MildlyMixing V ∧ WeakFlip V swap S ∧ HilbertGeneration V S ∧
    SingularToMixing.{v} V ∧ ∃ A, Avoids V S η A

theorem Tower.Ready.two {C : Clock X} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}
    (h : Ready C T ε η) (hη : 0 < η) (hr : Recurring (along T C.P)) :
    RigidWitness X (along T C.P) η ∧ MildWitness.{v,_} X (along T C.P) η := by
  obtain ⟨B,hi,_,hw⟩ := h.realize
  refine ⟨⟨_,h.weak hr,flat_flip h.toSpaceRoom,(rigidPlan C T).avoids h.toSpaceRoom hη⟩,
    ⟨B.system T,hi.mild h hr hw,⟨B.swap_preserves T,swap_twice,B.swap_commutes T,hw⟩,
      (fun _ h₁ h₂ => hw.generated h₁ h₂),?_,B.avoids h.toSpaceRoom hη⟩⟩
  intro K _ _ _ W hw'
  exact hw.singular (T := B.system T) hr.times W hw'

theorem three (C : Clock X) {η : ℝ} (hη : 0 < η) :
    ∃ S : Set ℕ, Recurring S ∧ OdometerWitness C S η ∧
      RigidWitness X S η ∧ MildWitness.{v,_} X S η := by
  obtain ⟨ε,he⟩ := budget_exists (show 0 < η/8 by positivity)
  obtain ⟨T,ht,hT⟩ := positive ε he.positive
  obtain ⟨u,hu,h,_,_⟩ := allocate C he ht 1 (fun _ _ => 1)
  let D := C.select u hu
  have hr := hT D.P D.positive D.grows
  have hp : Placed D T ε η := { h.places with
    budget := { he with total := he.total.trans (by linarith) } }
  exact ⟨_,hr,hp.odometer hr,h.two hη hr⟩
end Witness
end
end

/-! ## Witness.Main -/

/-! One prescribed odometer, one set of positive integers, all four witnesses. -/
section
noncomputable section
namespace Witness
open Tower Torus
universe v
variable {X : Type*} [MeasurableSpace X]

theorem theoremA (C : Clock X) {η : ℝ} (hη : 0 < η) (hu : η < 1/2) :
    ∃ S : Set ℕ, Recurring S ∧ OdometerWitness C S η ∧
      AnalyticWitness S η ∧ RigidWitness X S η ∧ MildWitness.{v,_} X S η := by
  obtain ⟨ε,he⟩ := budget_exists (show 0 < η/100 by positivity)
  obtain ⟨T,ht,hT⟩ := positive ε he.positive
  let W : Words T ε := fun j => Classical.choice (encode (T j) (he.positive j) (he.positive j))
  obtain ⟨a,b,h⟩ := resonate C.grows W he.positive
  have he' : Budget ε (η/8) := { he with total := he.total.trans (by linarith) }
  obtain ⟨u,hu',hs,⟨D⟩⟩ := allocate_all C he' ht h
  let L := C.select u hu'
  have hr := hT L.P L.positive L.grows
  have ho : Placed L T ε η := { hs.places with
    budget := { he with total := he.total.trans (by linarith) } }
  exact ⟨_,hr,ho.odometer hr,D.analytic_witness he hη hu ht L.positive h.dense hr,
    hs.two hη hr⟩
end Witness
end
end

/-! ## Witness.Separable -/

/-! Existence of maximal spectral measures, not just an implication
about putative representatives. No separability of a comparison
representation is needed for the vector version. -/
section
noncomputable section
namespace Witness
open Mixing MeasureTheory MeasurableSpace TopologicalSpace Filter
variable {X : Type*} [m : MeasurableSpace X]

theorem Clock.countablyGenerated (C : Clock X) : CountablyGenerated X := by
  classical
  let F := fun p : ℕ × Finset ℕ => C.read p.1 ⁻¹' (p.2 : Set ℕ)
  refine ⟨Set.range F, Set.countable_range _, le_antisymm ?_ ?_⟩
  · apply le_trans (le_of_eq C.generates)
    apply generateFrom_le
    rintro _ ⟨j,B,rfl⟩
    apply measurableSet_generateFrom
    refine ⟨(j,(Finset.range (C.P j)).filter (· ∈ B)),?_⟩
    ext x
    simp [F,C.bound j x]
  · apply generateFrom_le
    rintro _ ⟨p,rfl⟩
    exact (Set.to_countable (p.2 : Set ℕ)).measurableSet.preimage (C.measurable p.1)

theorem Clock.hasSpectralType (C : Clock X) (T : Dyn (X × ZMod 2)) :
    (maximalSpectralType T.koopmanZeroRep).Nonempty := by
  let _ := C.countablyGenerated
  have _ : CountablyGenerated (X × ZMod 2) := inferInstance
  have _ : IsProbabilityMeasure T.measure := T.probability
  have _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have _ : SecondCountableTopology (Lp ℂ 2 T.measure) := inferInstance
  have _ : SecondCountableTopology (meanZero T.measure) := inferInstance
  exact maximalSpectralType_nonempty _

theorem Recurring.free {S : Set ℕ} (hr : Recurring S) :
    ∃ p ∈ freeUltrafilters ZZ, atTime '' S ∈ p := by
  have _ := hr.times.neBot
  let p := Ultrafilter.of (Witness.times S)
  have hp : (p : Filter ZZ) ≤ Witness.times S := Ultrafilter.of_le _
  exact ⟨p,hp.trans inf_le_left,le_principal_iff.mp (hp.trans inf_le_right)⟩
end Witness
end
end

/-! ## Witness.Limits -/

/-! Write the operator limit using exactly the positive-time filter
of the manuscript; simultaneously give a sequence witnessing rigidity. -/
section
noncomputable section
namespace Witness
open Filter MeasureTheory Mixing
open scoped InnerProductSpace Topology
variable {X : Type*} [MeasurableSpace X] {S : Set ℕ} {T : Dyn X} {J : X → X}

theorem UnboundedTimes.infinite (hs : UnboundedTimes S) : S.Infinite := by
  intro hf
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨n,hn,hg⟩ := hs.2 b
  exact hg.not_ge (hb hn)

theorem UnboundedTimes.sequence (hs : UnboundedTimes S) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ (∀ i, r i ∈ S) ∧ Tendsto r atTop (via S) := by
  choose f hf hg using hs.2
  let a := Nat.rec (motive := fun _ => ℕ) (f 0) (fun _ x => f x)
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun i => hg (a i)
  have hm : ∀ i, a i ∈ S := by
    rintro (_|i)
    · exact hf _
    · exact hf _
  exact ⟨a,ha,hm,tendsto_inf.mpr ⟨ha.tendsto_atTop,
    tendsto_principal.mpr (.of_forall hm)⟩⟩

theorem atTime_via (S : Set ℕ) : Tendsto atTime (via S) (times S) := by
  refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr ?_⟩
  · have h := atTime_inj.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h
    exact h.mono_left inf_le_left
  · exact via_iff.mpr ⟨0,fun n _ hn => ⟨n,hn,rfl⟩⟩

theorem atTime_pow (n : ℕ) : atTime n = step ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [atTime_add,ih,pow_succ]; rfl

/-- Equation (1.4) as scalar weak-operator tests for all complex L² vectors. -/
theorem equation_1_4 (h : WeakFlip T J S) (x y : Lp ℂ 2 T.measure) :
    Tendsto (fun n : ℕ => ⟪x,(T.koopmanRep step ^ n) y⟫_ℂ) (via S)
      (𝓝 ⟪x,pull h.preserves h.twice ((5/8 : ℂ) • y +
        (3/16 : ℂ) • (T.koopmanRep step y + (T.koopmanRep step)⁻¹ y))⟫_ℂ) := by
  have hu := (h.equation x y).comp (atTime_via S)
  simpa only [Function.comp_def,atTime_pow,map_pow,average,map_inv] using hu

theorem FlipLimit.rigidity (h : FlipLimit T J S) {r : ℕ → ℕ}
    (hr : Tendsto r atTop (via S)) (x : Lp ℂ 2 T.measure) :
    Tendsto (fun i => (T.koopmanRep step ^ (2*r i)) x) atTop (𝓝 x) := by
  simpa only [Function.comp_def,atTime_pow,map_pow] using (h.rigid x).comp hr

end Witness
end
end

/-! ## Witness.EigenSpan -/

/-! The lower distal-rank bound in the Hilbert space itself, hence
unchanged by completing the sigma algebra. -/
section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {T : Dyn X} {S : Set ℕ} {J : X → X}

theorem eigen_of_scalar {f : Lp ℂ 2 T.measure} {z : ℂ}
    (h : T.koopmanRep step f = z • f) : Eigen T.koopmanRep f := by
  by_cases hf : f = 0
  · exact ⟨1,norm_one,by rw [hf,map_zero,smul_zero]⟩
  have he := congrArg norm h
  rw [LinearIsometryEquiv.norm_map,norm_smul] at he
  refine ⟨z,?_,h⟩
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hf) (he.symm.trans (one_mul _).symm)

theorem FlipLimit.not_purePoint (hf : FlipLimit T J S) (hr : ColorReturns S)
    {A : Set X} (ha : MeasurableSet A) (hJ : ∀ x, J x ∈ A ↔ x ∉ A) :
    ¬ PurePoint T := by
  let F : Lp ℂ 2 T.measure →L[ℂ] Lp ℂ 2 T.measure :=
    (pull hf.preserves hf.twice).toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id ℂ _
  let E := {f | ∃ z : ℂ, T.koopmanRep step f = z • f}
  have hle : Submodule.span ℂ E ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro f ⟨z,h⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hf.strong.fixed hr (eigen_of_scalar h)))
  have ht := (Submodule.span ℂ E).topologicalClosure_minimal hle F.isClosed_ker
  intro h
  rw [show (Submodule.span ℂ E).topologicalClosure = ⊤ from h] at ht
  let f := indicatorConstLp 2 ha (measure_ne_top T.measure A) (1 : ℂ)
  have hfix : pull hf.preserves hf.twice f = f :=
    sub_eq_zero.mp (show F f = 0 from LinearMap.mem_ker.mp (ht (Submodule.mem_top : f ∈ ⊤)))
  have h₁ : ⇑f =ᵐ[T.measure] A.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  have h₂ := pull_ae hf.preserves hf.twice f
  rw [hfix] at h₂
  obtain ⟨x,hx⟩ := ((h₁.symm.trans h₂).trans
    (hf.preserves.quasiMeasurePreserving.ae_eq_comp h₁)).exists
  by_cases hx' : x ∈ A <;> simp [Set.indicator,hJ,hx'] at hx

end Witness
end
end

/-! ## Witness.Sheets -/

/-! The two eigenfunction factors really are the quotients by
the limiting involutions, on the nose as two-sheet maps. -/
section
noncomputable section
namespace Witness
open Torus MeasureTheory MeasurableSpace
variable {X Y : Type*}

theorem sheets_swap : Sheets (swap (X := X)) Prod.fst := by
  refine ⟨fun x => ⟨(x,0),rfl⟩,?_,?_⟩
  · intro x hx
    exact (show ∀ z : ZMod 2, 1 + z ≠ z by decide) _ (congrArg Prod.snd hx)
  · rintro ⟨x,e⟩ ⟨y,f⟩
    constructor
    · intro h
      exact ((show ∀ e f : ZMod 2, e = f ∨ e = 1 + f by decide) e f).imp
        (Prod.ext h) (Prod.ext h)
    · rintro (h|h) <;> have he := congrArg Prod.fst h <;> exact he

theorem sheets_torus (θ : C1 → C1) : Sheets H (quotient θ) := by
  refine ⟨fun p => ⟨choosePoint θ p,?_⟩,H_free,?_⟩
  · exact Prod.ext rfl (by simp only [choosePoint,quotient,halve_double,add_sub_cancel_right])
  · intro p q
    constructor
    · intro h
      have h₁ := congrArg Prod.fst h
      have hx : p.1 = q.1 := h₁
      have hy : (2:ℕ) • p.2 - θ p.1 = (2:ℕ) • q.2 - θ q.1 := congrArg Prod.snd h
      rw [hx] at hy
      exact (halves (sub_left_inj.mp hy)).imp (Prod.ext hx) (Prod.ext hx)
    · rintro (rfl|rfl)
      · rfl
      · exact quotient_half θ _

theorem first_discrete (a : C1) : DiscreteSpectrum (rotation m a) := by
    apply le_antisymm _ (characterSets_le _)
    intro A hA
    refine measurableSet_generateFrom ⟨phase,phase a,phase.continuous.measurable,
      phase_norm,phase_norm a,.of_forall (fun x => ?_),phase '' A,
      (phase.continuous.measurableEmbedding phase_inj).measurableSet_image' hA,?_⟩
    · rw [rotate,phase_add]
    · exact (Set.preimage_image_eq _ phase_inj).symm

end Witness
end
end

/-! ## Witness.RankTwo -/

/-! A two-stage measurable distal tower in coordinates. The first
stage has discrete spectrum. The second is a translation on
a compact metrizable group with its normalized invariant law.
A proper closed span of eigenvectors excludes rank one. -/
section
noncomputable section
namespace Witness
open MeasureTheory Torus
variable {X : Type*} [MeasurableSpace X]

variable {S : Set ℕ}

theorem rank_coin (C : Clock X) {c : X → ZMod 2} (hc : Measurable c)
    (he : Ergodic ((skew coin C.R hc).act step) (skew coin C.R hc).measure)
    (hf : FlipLimit (skew coin C.R hc) swap S) (hr : ColorReturns S) :
    RankTwo (skew coin C.R hc) C.R coin := by
  exact ⟨he,C.unique.ergodic,C.discrete,inferInstance,inferInstance,inferInstance,
    inferInstance,coin_prob,coin_inv,rfl,⟨c,hc,skew_step _ _ _⟩,
    hf.not_purePoint hr ((measurableSet_singleton (0 : ZMod 2)).preimage measurable_snd)
      (fun p => (show ∀ a : ZMod 2, 1+a=0 ↔ a ≠ 0 by decide) p.2)⟩

theorem rank_torus {a b : C1} {g : C(C1,ℝ)} (hu : UniqueLaw (rotor a b g))
    (hf : FlipLimit (rotor a b g) H S) (hr : ColorReturns S) :
    RankTwo (rotor a b g) (rotation m a) m := by
  have hp : MeasurePreserving Prod.fst (rotor a b g).measure (rotation m a).measure :=
    measurePreserving_fst (ν := m)
  have h₀ := hp.ergodic_of_ergodic_semiconj hu.ergodic
    ((rotation m a).preserves step).measurable
    (fun p => by rw [rotor,skew_step])
  obtain ⟨A,hA,hs⟩ := sheet (θ := fun _ => 0) measurable_const
  exact ⟨hu.ergodic,h₀,first_discrete a,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,rfl,
    ⟨fun x => b + wrap (g x), (show Continuous fun x => b + wrap (g x) by fun_prop).measurable,
      skew_step m (rotation m a) (c := fun x => b + wrap (g x))
      ((show Continuous fun x => b + wrap (g x) by fun_prop).measurable)⟩,
    hf.not_purePoint hr hA hs⟩

end Witness
end
end

/-! ## Palomar.Solution -/

/-! Proofs of the review targets, with no extra hypotheses.
The same quadruple of systems delivers all the asserted limits. -/
section
noncomputable section
namespace Witness.Submission
open Mixing Torus MeasureTheory Filter
open scoped Topology InnerProductSpace
universe u v w
variable {X : Type u} [MeasurableSpace X] {C : Clock X} {S : Set ℕ} {η : ℝ}

theorem strong {T : Dyn X} {J : X → X} (h : FlipLimit T J S) : Strong T J S := by
  refine ⟨h.preserves,h.twice,h.commutes,fun f => ?_,fun f => ?_⟩
  · simpa only [atTime_pow,map_pow] using h.strong f
  · simpa only [atTime_pow,map_pow] using h.rigid f

theorem odometer (hr : Recurring S) (h : OdometerWitness C S η) : Odometer C S η := by
  obtain ⟨c,hc,he,hk,_,hf,ha⟩ := h
  refine ⟨c,hc,rank_coin C hc he hf hr.colors,?_,hk,sheets_swap,strong hf,ha⟩
  intro x e
  rw [skew_step]
  exact Prod.ext rfl (add_comm _ _)

theorem analytic (hr : Recurring S) (h : AnalyticWitness S η) : TorusCase S η := by
  obtain ⟨a,b,g,θ,hm,hg,ht,hs,hd,hdist,ho,hu,hk,_,hf,ha⟩ := h
  exact ⟨a,b,g,θ,hm,hg,ht,hs,hd,hdist,ho,hu,rank_torus hu hf hr.colors,hk,
    sheets_torus θ,strong hf,ha⟩

theorem weak (h : RigidWitness X S η) : Weak X S η := by
  obtain ⟨T,he,hf,ha⟩ := h
  exact ⟨T,fun f _ hz => he f (eigen_of_scalar hz),strong hf,ha⟩

theorem mild (C : Clock X) (hr : Recurring S) (h : MildWitness.{v,u} X S η) :
    Mild.{u,v} X S η := by
  obtain ⟨T,hm,hf,hg,hs,ha⟩ := h
  refine ⟨T,?_,fun p hp hS => ⟨hg p hp hS,hf.equation.inverses (T := T) hp hS⟩,
    ⟨C.hasSpectralType T,?_⟩,
    ⟨hf.preserves,hf.twice,hf.commutes,equation_1_4 hf⟩,ha⟩
  · intro f a h₁ h₂
    exact hm f ⟨a,h₁,by simpa only [atTime_pow,map_pow] using h₂⟩
  · intro K _ _ _ W hw
    exact ⟨hs W hw,vector_singular (hf.equation.reduced (T := T) hr.times W hw)⟩

theorem theoremA_and_1_4 (C : Clock X) (η : ℝ) (hη : 0 < η) (hu : η < 1/2) :
    ∃ S, Conclusion.{u,v,w} C η S := by
  obtain ⟨S,hr,ha,hb,hc,hd⟩ := Witness.theoremA.{v,u} C hη hu
  exact ⟨S,hr.times.1,hr.times.infinite,hr.times.sequence,hr.free,hr.colors,
    ColorReturns.allOpenReturns hr.colors,odometer hr ha,analytic hr hb,weak hc,mild C hr hd⟩

theorem solve : TheoremA.{u,v,w} := fun {_} [_] => theoremA_and_1_4

theorem inverseLimit : InverseLimitTheoremA.{v,w} := fun D => theoremA_and_1_4 D.clock

/-- A version whose hypothesis literally says the inverse limit is infinite. -/
theorem for_infinite_limit (q : ℕ → ℕ) (hq : ∀ i, 0 < q i)
    (hd : ∀ {i j}, i ≤ j → q i ∣ q j) (hi : (Periods.compatible q hd).Infinite)
    (η : ℝ) (hη : 0 < η) (hu : η < 1/2) :
    let D : Periods := ⟨q,hq,(Periods.infinite_iff q hd hq).mp hi,hd⟩
    ∃ S, Conclusion.{0,v,w} D.clock η S :=
  inverseLimit _ η hη hu

end Witness.Submission
end
end
