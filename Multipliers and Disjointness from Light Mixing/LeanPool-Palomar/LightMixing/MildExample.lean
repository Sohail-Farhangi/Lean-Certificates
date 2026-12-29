module

public import LightMixing.Contractions
public import LightMixing.SupportFactors
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProductMeasure
public import Mixing.FMZAdditional
public import Mixing.FMZChacon
public import Mixing.FMZGeneration
public import Mixing.FMZLimits
public import Mixing.FMZRepresentations
public import Mixing.FMZSystems

@[expose] public section

/-! ## LightMixing.ExamplesChaconOrbit -/

/-! # Freeness of the Chacon odometer tower -/

section

namespace LightMixing

open Mixing MeasureTheory MeasurableSpace Set Filter

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Every bottom point has an infinite orbit, as the return times advance
the odometer by distinct nonnegative integers. -/
theorem chacon_bottom_free (x : ChaconOdometer) (j : ℤ) (hj : j ≠ 0) :
    chaconTowerSystem.act (Multiplicative.ofAdd j) (x,false) ≠ (x,false) := by
  intro hfix
  let f (i : ℤ) := chaconTowerSystem.act (Multiplicative.ofAdd i) (x,false)
  have hper : Function.Periodic f j := by
    intro i
    change chaconTowerSystem.act (Multiplicative.ofAdd i * Multiplicative.ofAdd j)
        (x,false) = _
    rw [chaconTowerSystem.act_mul, Function.comp_apply,hfix]
  have hfin : (range f).Finite := by
    apply ((finite_Ico (0 : ℤ) j.natAbs).image f).subset
    rintro _ ⟨n,rfl⟩
    refine ⟨n % j, ⟨Int.emod_nonneg n hj, Int.emod_lt n hj⟩, ?_⟩
    have hmod := Int.emod_add_mul_ediv n j
    rw [mul_comm] at hmod
    rw [eq_sub_of_add_eq hmod]
    simpa only [Int.cast_id] using (hper.sub_int_mul_eq (x := n) (n / j))
  let g (m : ℕ) : ChaconOdometer × Bool := (x + m,false)
  have hinj : Function.Injective g := by
    intro m n h
    exact Nat.cast_injective (add_left_cancel (congrArg Prod.fst h :
        x + (m : ChaconOdometer) = x + (n : ChaconOdometer)))
  have hsub : range g ⊆ range f := by
    rintro _ ⟨m,rfl⟩
    exact ⟨chaconReturnSum m x, chaconTower_return_action m x⟩
  exact (infinite_range_of_injective hinj) (hfin.subset hsub)

/-- The unoccupied portion of the upper level is null. Every other
point is a bottom point or maps to one after a single iterate. -/
theorem chacon_ae_free :
    ∀ᵐ w ∂chaconTowerSystem.measure, ∀ j : ℤ, j ≠ 0 →
      chaconTowerSystem.act (Multiplicative.ofAdd j) w ≠ w := by
  have hs : ∀ᵐ w ∂chaconTowerSystem.measure, w.2 = false ∨ w.1 ∈ chaconSpacer :=
    ae_twoLevelTower_supported _ _ chaconSpacer_measurable
  filter_upwards [hs] with w hw
  rcases w with ⟨x,b⟩
  intro j hj
  cases b with
  | false => exact chacon_bottom_free x j hj
  | true =>
    have hx : x ∈ chaconSpacer := hw.resolve_left (by simp)
    intro hfix
    have h := congrArg (chaconTowerSystem.act (Multiplicative.ofAdd 1)) hfix
    change (chaconTowerSystem.act (Multiplicative.ofAdd 1) ∘
      chaconTowerSystem.act (Multiplicative.ofAdd j)) (x,true) = _ at h
    rw [← chaconTowerSystem.act_mul, mul_comm, chaconTowerSystem.act_mul,
      Function.comp_apply, chaconTower_top_step x hx] at h
    exact chacon_bottom_free _ j hj h

end LightMixing
end

/-! ## LightMixing.Degree -/

/-! # Support tests and the degree bound

The action need not be abelian. Only the finitely supported weak limit enters this argument.
All measures on fibers are conditional measures in the standard Borel model.
-/

section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LightMixing

variable {X Y ι : Type*} [Fintype ι]

/-- Applying a finite positive average of composition operators to an indicator
and retaining the support records exactly which rows hit the given set. -/
theorem degree_hit_iff (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (S : ι → X → X) (A : Set X) (x : X) :
    0 < ∑ i, w i * A.indicator (fun _ ↦ (1 : ℝ)) (S i x) ↔ ∃ i, S i x ∈ A := by
  classical
  constructor
  · intro h
    by_contra! e
    simp [indicator_of_notMem, e] at h
  · rintro ⟨j,hj⟩
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : S i x ∈ A
      · simpa only [indicator_of_mem hi, mul_one] using (hw i).le
      · simp [indicator_of_notMem hi]
    · exact ⟨j, Finset.mem_univ _, by simpa only [indicator_of_mem hj, mul_one] using hw j⟩

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- The factor records the measurable supports of a specific escaping limit. -/
def RecordsFiniteSupports (μ : Measure X) (π : X → Y)
    (w : ι → ℝ) (S : ι → X ≃ᵐ X) : Prop :=
  ∀ A : Set X, MeasurableSet A → ∃ B : Set Y, MeasurableSet B ∧
    ∀ᵐ x ∂μ, 0 < ∑ i, w i * A.indicator (fun _ ↦ (1 : ℝ)) (S i x) ↔ π x ∈ B

/-- Countably many hitting tests recover a finite subset exactly. -/
theorem degree_range_subset {α β Z : Type*} [Finite β]
    [TopologicalSpace Z] [SecondCountableTopology Z] [T1Space Z]
    (f : α → Z) (g : β → Z)
    (h : ∀ A : TopologicalSpace.countableBasis Z,
      (∃ i, f i ∈ (A : Set Z)) → ∃ j, g j ∈ (A : Set Z)) :
    range f ⊆ range g := by
  rintro _ ⟨i, rfl⟩
  by_contra e
  obtain ⟨A,hA,hfi,hs⟩ := (TopologicalSpace.isBasis_countableBasis Z).mem_nhds_iff.mp
    ((finite_range g).isClosed.isOpen_compl.mem_nhds e)
  obtain ⟨j,hj⟩ := h ⟨A,hA⟩ ⟨i,hfi⟩
  exact hs hj (mem_range_self j)

/-- On a single conull set, every pair in a fiber has the same unordered row. -/
theorem RecordsFiniteSupports.conull_rows [StandardBorelSpace X]
    {μ : Measure X} {π : X → Y} {w : ι → ℝ} {S : ι → X ≃ᵐ X}
    (h : RecordsFiniteSupports μ π w S) (hw : ∀ i, 0 < w i) :
    ∃ C : Set X, C ∈ ae μ ∧
      ∀ x ∈ C, ∀ z ∈ C, π x = π z → range (fun i ↦ S i x) = range (fun i ↦ S i z) := by
  let := upgradeStandardBorel X
  let 𝒜 := TopologicalSpace.countableBasis X
  have hA (A : 𝒜) := h A.1 (TopologicalSpace.isOpen_of_mem_countableBasis A.2).measurableSet
  choose B _ hB using hA
  let C := {x : X | ∀ A : 𝒜, (∃ i, S i x ∈ A.1) ↔ π x ∈ B A}
  have hC : C ∈ ae μ := by
    apply ae_all_iff.2
    intro A
    filter_upwards [hB A] with x hx
    exact (degree_hit_iff w hw (fun i ↦ ⇑(S i)) A.1 x).symm.trans hx
  refine ⟨C,hC,?_⟩
  intro x hx z hz hxz
  apply Subset.antisymm <;> apply degree_range_subset
  · exact fun A hp ↦ (hz A).mpr (hxz ▸ (hx A).mp hp)
  · exact fun A hp ↦ (hx A).mpr (hxz.symm ▸ (hz A).mp hp)

/-- Every conull fiber has at most as many points as the number of summands.
This is pointwise after a common null set is removed. -/
theorem RecordsFiniteSupports.conull_degree [StandardBorelSpace X] [Nonempty ι]
    {μ : Measure X} {π : X → Y} {w : ι → ℝ} {S : ι → X ≃ᵐ X}
    (h : RecordsFiniteSupports μ π w S) (hw : ∀ i, 0 < w i) :
    ∃ C : Set X, C ∈ ae μ ∧ ∀ y, ∃ s : Finset X, s.card ≤ Fintype.card ι ∧
      ∀ z ∈ C, π z = y → z ∈ s := by
  classical
  obtain ⟨C, hC, hr⟩ := h.conull_rows hw
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨C, hC, fun y ↦ ?_⟩
  by_cases e : ∃ x ∈ C, π x = y
  · obtain ⟨x,hx, rfl⟩ := e
    refine ⟨Finset.univ.image (fun i ↦ (S j).symm (S i x)), Finset.card_image_le.trans
      (le_of_eq Finset.card_univ), ?_⟩
    intro z hz he
    have : S j z ∈ range (fun i ↦ S i x) := by rw [← hr z hz x hx he]; exact ⟨j,rfl⟩
    obtain ⟨i, hi⟩ := this
    change S i x = S j z at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [hi, MeasurableEquiv.symm_apply_apply]⟩
  · exact ⟨∅, Nat.zero_le _, fun z hz he ↦ (e ⟨z,hz,he⟩).elim⟩

/-- No diffuse part survives in the disintegration. -/
theorem RecordsFiniteSupports.ae_degree [StandardBorelSpace X] [Nonempty ι]
    {μ : Measure X} {π : X → Y} {w : ι → ℝ} {S : ι → X ≃ᵐ X}
    (h : RecordsFiniteSupports μ π w S) (hw : ∀ i, 0 < w i)
    (ν : Measure Y) (κ : Kernel Y X) (hκ : κ ∘ₘ ν = μ)
    (hfib : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, π x = y) :
    ∀ᵐ y ∂ν, ∃ s : Finset X, s.card ≤ Fintype.card ι ∧
      ∀ᵐ x ∂κ y, x ∈ s := by
  obtain ⟨C,hC,hb⟩ := h.conull_degree hw
  rw [← hκ] at hC
  filter_upwards [hfib, Measure.ae_ae_of_ae_comp (p := fun x ↦ x ∈ C) hC] with y hy hz
  obtain ⟨s,hs,hsub⟩ := hb y
  refine ⟨s,hs,?_⟩
  filter_upwards [hy, hz] with x hx hz' using hsub x hz' hx

end LightMixing
end

/-! ## LightMixing.Examples -/

/-! # Reconstructing events from the supports of a polynomial in the powers

The countable family below is a cover modulo null sets. No measurable choice
of a cell depending on the starting point is required. -/

section

namespace LightMixing

open MeasureTheory MeasurableSpace Set Filter

variable {X : Type*} [m : MeasurableSpace X] [CountablySeparated X]

/-- Give an event a countable cover whose cells miss their own translates
by each of finitely many nontrivial times. -/
theorem orbit_separating_cover (μ : Measure X) (T : ℤ → X → X)
    (hT : ∀ n, Measurable (T n))
    (hfree : ∀ᵐ x ∂μ, ∀ n : ℤ, n ≠ 0 → T n x ≠ x)
    {ι : Type*} [Finite ι] (d : ι → ℤ) {A : Set X} (hA : MeasurableSet A) :
    ∃ C : (ι → ℕ × Bool) → Set X,
      (∀ u, MeasurableSet (C u)) ∧ A =ᵐ[μ] ⋃ u, C u ∧
      ∀ u i x, x ∈ C u → T (d i) x ∈ C u → d i = 0 := by
  classical
  obtain ⟨f,hf,hfi⟩ := measurable_injection_nat_bool_of_countablySeparated X
  let U : ℕ × Bool → Set X := fun b ↦ {x | f x b.1 = b.2}
  have hU (b : ℕ × Bool) : MeasurableSet (U b) :=
    ((measurable_pi_apply b.1).comp hf) (measurableSet_singleton b.2)
  let V : ι → ℕ × Bool → Set X := fun i b ↦
    if d i = 0 then univ else U b \ (T (d i)) ⁻¹' (U b)
  let C : (ι → ℕ × Bool) → Set X := fun u ↦ A ∩ ⋂ i, V i (u i)
  refine ⟨C, ?_, ?_, ?_⟩
  · intro u
    apply hA.inter
    apply MeasurableSet.iInter
    intro i
    dsimp only [V]
    split
    · exact MeasurableSet.univ
    · exact (hU _).diff (hT _ (hU _))
  · rw [eventuallyEqSet_iff]
    filter_upwards [hfree] with x hx
    constructor
    · intro hxA
      have ex (i : ι) : ∃ b, x ∈ V i b := by
        by_cases hi : d i = 0
        · exact ⟨(0,true), by simp [V,hi]⟩
        have diff : ∃ n, f (T (d i) x) n ≠ f x n := by
          by_contra! hn
          exact hx (d i) hi (hfi (funext hn))
        obtain ⟨n,hn⟩ := diff
        refine ⟨(n,f x n), ?_⟩
        simp only [V, hi, ite_false]
        exact ⟨rfl, hn⟩
      choose u hu using ex
      exact mem_iUnion.mpr ⟨u, hxA, mem_iInter.mpr hu⟩
    · intro hxC
      obtain ⟨u,hu⟩ := mem_iUnion.mp hxC
      exact hu.1
  · intro u i x hx hy
    by_contra hi
    have hx' : x ∈ V i (u i) := mem_iInter.mp hx.2 i
    have hy' : T (d i) x ∈ V i (u i) := mem_iInter.mp hy.2 i
    simp only [V, hi, ite_false] at hx' hy'
    exact hx'.2 hy'.1

/-- The measurable support of a positive average of a finite set of powers. -/
def orbitHit (T : ℤ → X → X) (E : Finset ℤ) (A : Set X) : Set X :=
  {x | ∃ k ∈ E, T k x ∈ A}

omit [CountablySeparated X] in
theorem orbitHit_measurable (T : ℤ → X → X) (hT : ∀ n, Measurable (T n))
    (E : Finset ℤ) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (orbitHit T E A) := by
  have heq : orbitHit T E A = ⋃ k : E, T k ⁻¹' A := by
    ext x
    simp [orbitHit]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ hT k hA

/-- The reconstruction in Lemma 5.1. It works for every σ-algebra containing
the null sets and all of the hit events, even without assuming invariance
of that σ-algebra. -/
theorem orbitHit_full (μ : Measure X) (T : ℤ → X → X)
    (hT : ∀ n, Measurable (T n)) (h0 : ∀ x, T 0 x = x)
    (hadd : ∀ i j x, T (i + j) x = T i (T j x))
    (hfree : ∀ᵐ x ∂μ, ∀ n : ℤ, n ≠ 0 → T n x ≠ x)
    (E : Finset ℤ) (hne : E.Nonempty)
    (H : MeasurableSpace X) (hsub : H ≤ m)
    (hmod : ∀ {A B : Set X}, MeasurableSet[m] A → MeasurableSet[H] B →
      A =ᵐ[μ] B → MeasurableSet[H] A)
    (hhit : ∀ {A : Set X}, MeasurableSet[m] A → MeasurableSet[H] (orbitHit T E A)) :
    H = m := by
  classical
  apply le_antisymm hsub
  intro A hA
  let a := E.min' hne
  let b := E.max' hne
  let d : E × E → ℤ := fun ij ↦ (ij.1.val - a) - (ij.2.val - b)
  obtain ⟨C,hC,heq,hsep⟩ := orbit_separating_cover (m := m) μ T hT hfree d hA
  apply hmod hA _ heq
  apply MeasurableSet.iUnion
  intro u
  let fa := (T (-a)) ⁻¹' C u
  let fb := (T (-b)) ⁻¹' C u
  have recover : C u = orbitHit T E fa ∩ orbitHit T E fb := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨a,E.min'_mem hne,?_⟩, ⟨b,E.max'_mem hne,?_⟩⟩
      · change T (-a) (T a x) ∈ C u
        rwa [← hadd, neg_add_cancel, h0]
      · change T (-b) (T b x) ∈ C u
        rwa [← hadd, neg_add_cancel, h0]
    · rintro ⟨⟨i,hi,hix⟩,⟨j,hj,hjx⟩⟩
      change T (-a) (T i x) ∈ C u at hix
      change T (-b) (T j x) ∈ C u at hjx
      rw [← hadd] at hix hjx
      let t : E × E := (⟨i,hi⟩,⟨j,hj⟩)
      have dt : d t = (i-a) - (j-b) := rfl
      have hzero := hsep u t _ hjx (by
        rw [← hadd, dt, show (i-a) - (j-b) + (-b+j) = -a+i by omega]
        exact hix)
      rw [dt] at hzero
      have ha : a ≤ i := E.min'_le i hi
      have hb : j ≤ b := E.le_max' j hj
      rwa [show -a+i = 0 by omega, h0] at hix
  rw [recover]
  exact (hhit (hT (-a) (hC u))).inter (hhit (hT (-b) (hC u)))

end LightMixing
end

/-! ## LightMixing.ExamplesAverage -/

/-! # Finite averages on indicator vectors

The weights are real and the representation is complex, in agreement with
the Koopman formalization. The initial calculation permits signed weights. -/

section

namespace LightMixing

open MeasureTheory MeasurableSpace Set Filter

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Evaluate a finite sum of composition operators on the vector of an event.
All representatives are compared almost everywhere. -/
theorem polynomial_indicator_ae (E : Finset ι) (w : ι → ℝ) (V : ι → X → X)
    (hV : ∀ i, MeasurePreserving (V i) μ μ) {A : Set X} (hA : MeasurableSet A) :
    (fun x ↦ ((∑ i ∈ E, w i • Lp.compMeasurePreserving (V i) (hV i)
      (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ))) x).re) =ᵐ[μ]
      (fun x ↦ ∑ i ∈ E, w i * A.indicator (fun _ ↦ (1 : ℝ)) (V i x)) := by
  classical
  let f := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)
  let F := fun i ↦ w i • Lp.compMeasurePreserving (V i) (hV i) f
  have h (i : ι) :
      (fun x ↦ (F i x).re) =ᵐ[μ]
        (fun x ↦ w i * A.indicator (fun _ ↦ (1 : ℝ)) (V i x)) := by
    have hf : ⇑f =ᵐ[μ] A.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_smul (w i) (Lp.compMeasurePreserving (V i) (hV i) f),
      Lp.coeFn_compMeasurePreserving f (hV i), (hV i).quasiMeasurePreserving.ae_eq_comp hf]
      with x h1 h2 h3
    change F i x = _ at h1
    rw [h1, Pi.smul_apply, h2, h3, Function.comp_apply, Complex.smul_re, smul_eq_mul]
    by_cases hx : V i x ∈ A
    · simp only [indicator_of_mem hx, Complex.one_re]
    · simp only [indicator_of_notMem hx, Complex.zero_re]
  have hE : ∀ᵐ x ∂μ, ∀ i ∈ E, (F i x).re =
      w i * A.indicator (fun _ ↦ (1 : ℝ)) (V i x) :=
    (eventually_all_finite E.finite_toSet).mpr (fun i _ ↦ h i)
  filter_upwards [Lp.coeFn_finsetSum E F, hE] with x hx he
  change ((∑ i ∈ E, F i) x).re = _
  rw [hx, Finset.sum_apply, Complex.re_sum]
  exact Finset.sum_congr rfl he

omit [MeasurableSpace X] in
/-- Strict positivity of the average detects the union of the inverse images. -/
theorem polynomial_indicator_pos (E : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ E, 0 < w i)
    (V : ι → X → X) (A : Set X) (x : X) :
    0 < ∑ i ∈ E, w i * A.indicator (fun _ ↦ (1 : ℝ)) (V i x) ↔ ∃ i ∈ E, V i x ∈ A := by
  classical
  constructor
  · intro h
    by_contra! H
    have hz : ∑ i ∈ E, w i * A.indicator (fun _ ↦ (1 : ℝ)) (V i x) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [indicator_of_notMem (H i hi), mul_zero]
    exact h.ne' hz
  · rintro ⟨i,hi,hi'⟩
    apply Finset.sum_pos'
    · intro j hj
      by_cases hx : V j x ∈ A
      · simpa only [indicator_of_mem hx, mul_one] using (hw j hj).le
      · simp only [indicator_of_notMem hx, mul_zero, le_refl]
    · exact ⟨i,hi,by simpa only [indicator_of_mem hi', mul_one] using hw i hi⟩

end LightMixing
end

/-! ## LightMixing.ExamplesBridge -/

/-! # From Koopman weak limits to finite supports

The ultrafilter in the lemmas can be drawn from any prescribed family.
For Lemma 5.1 we specialize to the family of all free ultrafilters. -/

section

namespace LightMixing

open Mixing MeasureTheory MeasurableSpace Set Filter

variable {G X Y ι : Type*} [CommGroup G] [m : MeasurableSpace X]
    [MeasurableSpace Y]

/-- An almost-everywhere representative for the limit of an indicator. -/
theorem eventLimit_polynomial (S : Mixing.System G X) (p : Ultrafilter G)
    (E : Finset ι) (w : ι → ℝ) (V : ι → X → X)
    (hV : ∀ i, MeasurePreserving (V i) S.measure S.measure)
    (hp : ∀ f, ultrafilterOperator S.koopmanRep p f =
      ∑ i ∈ E, w i • Lp.compMeasurePreserving (V i) (hV i) f)
    {A : Set X} (hA : MeasurableSet A) :
    S.eventLimit p hA =ᵐ[S.measure] (fun x ↦
      ∑ i ∈ E, w i * A.indicator (fun _ ↦ (1 : ℝ)) (V i x)) := by
  unfold Mixing.System.eventLimit
  simp only [hp]
  exact polynomial_indicator_ae E w V hV hA

/-- A positive average in the weak closure makes the entire hitting event
measurable in the support factor. -/
theorem supportSigma_measurableSet_hit (S : Mixing.System G X) (P : Set (Ultrafilter G))
    {p : Ultrafilter G} (hp : p ∈ P)
    (E : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ E, 0 < w i)
    (V : ι → X → X) (hV : ∀ i, MeasurePreserving (V i) S.measure S.measure)
    (hlim : ∀ f, ultrafilterOperator S.koopmanRep p f =
      ∑ i ∈ E, w i • Lp.compMeasurePreserving (V i) (hV i) f)
    {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet[S.supportSigma P] {x | ∃ i ∈ E, V i x ∈ A} := by
  apply S.supportSigma_measurableSet_of_ae_eq P _ (S.supportSigma_measurableSet_pos P hp hA)
  · rw [eventuallyEqSet_iff]
    filter_upwards [eventLimit_polynomial S p E w V hV hlim hA] with x hx
    simp only [hx, polynomial_indicator_pos E w hw V A]
  · rw [show {x | ∃ i ∈ E, V i x ∈ A} = ⋃ i : E, V i ⁻¹' A by ext; simp]
    exact MeasurableSet.iUnion fun i ↦ (hV i).measurable hA

/-- For any presentation of the support factor by a map, the hypothesis
of the degree and uniformity results follows from the actual operator limit. -/
theorem recordsFiniteSupports_of_operator [Fintype ι] (S : Mixing.System G X)
    (P : Set (Ultrafilter G)) {p : Ultrafilter G} (hp : p ∈ P)
    (w : ι → ℝ) (V : ι → X ≃ᵐ X) (hV : ∀ i, MeasurePreserving (V i) S.measure S.measure)
    (hlim : ∀ f, ultrafilterOperator S.koopmanRep p f =
      ∑ i, w i • Lp.compMeasurePreserving (V i) (hV i) f)
    (π : X → Y)
    (hπ : ∀ A : Set X, MeasurableSet[S.supportSigma P] A →
      ∃ B : Set Y, MeasurableSet B ∧ A =ᵐ[S.measure] π ⁻¹' B) :
    RecordsFiniteSupports S.measure π w V := by
  intro A hA
  obtain ⟨B,hB,he⟩ := hπ _ (S.supportSigma_measurableSet_pos P hp hA)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventLimit_polynomial S p Finset.univ w (fun i ↦ V i) hV hlim hA,
    eventuallyEqSet_iff.mp he] with x hx he'
  change 0 < S.eventLimit p hA x ↔ π x ∈ B at he'
  rwa [hx] at he'

/-- Lemma 5.1 for an arbitrary prescribed family of ultrafilters. -/
theorem supportGenerated_of_polynomial [CountablySeparated X]
    (S : Mixing.System (Multiplicative ℤ) X) (P : Set (Ultrafilter (Multiplicative ℤ)))
    (hfree : ∀ᵐ x ∂S.measure, ∀ n : ℤ, n ≠ 0 → S.act (Multiplicative.ofAdd n) x ≠ x)
    {p : Ultrafilter (Multiplicative ℤ)} (hp : p ∈ P)
    (E : Finset ℤ) (hne : E.Nonempty) (w : ℤ → ℝ) (hw : ∀ i ∈ E, 0 < w i)
    (hlim : ∀ f, ultrafilterOperator S.koopmanRep p f =
      ∑ i ∈ E, w i • S.koopmanRep (Multiplicative.ofAdd i) f) :
    S.IsSupportGenerated P := by
  let T : ℤ → X → X := fun i ↦ S.act (Multiplicative.ofAdd i)
  have hT (i : ℤ) : MeasurePreserving (T i) S.measure S.measure := S.preserves _
  have h0 (x : X) : T 0 x = x := congrFun S.act_one x
  have hadd (i j : ℤ) (x : X) : T (i + j) x = T i (T j x) :=
    congrFun (S.act_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j)) x
  exact orbitHit_full S.measure T (fun i ↦ (hT i).measurable) h0 hadd hfree E hne
    (S.supportSigma P) (S.supportSigma_le P)
    (fun hA hB he ↦ S.supportSigma_measurableSet_of_ae_eq P hA hB he)
    (fun hA ↦ supportSigma_measurableSet_hit S P hp E w hw T hT hlim hA)

/-- Lemma 5.1. Any escaping positive finite polynomial limit generates
all the supports of an aperiodic transformation. -/
theorem lemma5_1 [CountablySeparated X]
    (S : Mixing.System (Multiplicative ℤ) X)
    (hfree : ∀ᵐ x ∂S.measure, ∀ n : ℤ, n ≠ 0 → S.act (Multiplicative.ofAdd n) x ≠ x)
    {p : Ultrafilter (Multiplicative ℤ)} (hp : p ∈ freeUltrafilters (Multiplicative ℤ))
    (E : Finset ℤ) (hne : E.Nonempty) (w : ℤ → ℝ) (hw : ∀ i ∈ E, 0 < w i)
    (hlim : ∀ f, ultrafilterOperator S.koopmanRep p f =
      ∑ i ∈ E, w i • S.koopmanRep (Multiplicative.ofAdd i) f) :
    S.IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) :=
  supportGenerated_of_polynomial S _ hfree hp E hne w hw hlim

end LightMixing
end

/-! ## LightMixing.ExamplesFailure -/

/-! # A finite power limit obstructs light mixing

The disjointness argument for the two-term Chacon limit works for arbitrary
positive finite polynomials. We choose the second event to be a sufficiently
distant translate of one cell of the separating cover. -/

section

namespace LightMixing

open Mixing MeasureTheory MeasurableSpace Set Filter

variable {X : Type*} [MeasurableSpace X] [CountablySeparated X]

/-- Aperiodic actions with an escaping finite polynomial limit are not
lightly mixing. No uniformity hypothesis on the weights is needed. -/
theorem not_light_of_polynomial
    (S : Mixing.System (Multiplicative ℤ) X)
    (hfree : ∀ᵐ x ∂S.measure, ∀ n : ℤ, n ≠ 0 → S.act (Multiplicative.ofAdd n) x ≠ x)
    {p : Ultrafilter (Multiplicative ℤ)} (hp : p ∈ freeUltrafilters (Multiplicative ℤ))
    (E : Finset ℤ) (hne : E.Nonempty) (w : ℤ → ℝ)
    (hlim : ∀ f, ultrafilterOperator S.koopmanRep p f =
      ∑ i ∈ E, w i • S.koopmanRep (Multiplicative.ofAdd i) f) :
    ¬ S.IsLightlyMixing := by
  classical
  intro h
  let T : ℤ → X → X := fun i ↦ S.act (Multiplicative.ofAdd i)
  have hT (i : ℤ) : MeasurePreserving (T i) S.measure S.measure := S.preserves _
  have hadd (i j : ℤ) (x : X) : T (i + j) x = T i (T j x) :=
    congrFun (S.act_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j)) x
  let b := E.max' hne + 1
  let d : E → ℤ := fun i ↦ i.val - b
  obtain ⟨C,hC,heq,hsep⟩ := orbit_separating_cover S.measure T
    (fun i ↦ (hT i).measurable) hfree d MeasurableSet.univ
  have ex : ∃ u, 0 < S.measure (C u) := by
    by_contra! hz
    have hnull := measure_iUnion_null (fun u ↦ nonpos_iff_eq_zero.mp (hz u))
    rw [← measure_congr heq, measure_univ] at hnull
    exact one_ne_zero hnull
  obtain ⟨u,hu⟩ := ex
  have hpos := (S.isLightlyMixingAlong_iff_eventLimit p).mp
    (S.isLightlyMixing_iff_free.mp h p hp) _ (hC u) hu
  have hrep := eventLimit_polynomial S p E w T hT hlim (hC u)
  have empty : ∀ᵐ x ∂S.measure, x ∉ (T b) ⁻¹' (C u) := by
    filter_upwards [hpos,hrep] with x hx he
    intro hbx
    have nohit (i : ℤ) (hi : i ∈ E) : T i x ∉ C u := by
      intro hix
      have hd := hsep u ⟨i,hi⟩ (T b x) hbx (by
        change T (i-b) (T b x) ∈ C u
        rwa [← hadd, sub_add_cancel])
      have hm := E.le_max' i hi
      change i - (E.max' hne + 1) = 0 at hd
      omega
    rw [he, Finset.sum_eq_zero fun i hi ↦ by rw [indicator_of_notMem (nohit i hi), mul_zero]]
      at hx
    exact lt_irrefl _ hx
  have hz : S.measure ((T b) ⁻¹' (C u)) = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp empty
  rw [(hT b).measure_preimage (hC u).nullMeasurableSet] at hz
  exact hu.ne' hz

end LightMixing
end

/-! ## LightMixing.ExamplesChacon -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # The classical Chacon system

The scalar coefficient and injectivity calculations below are adapted from
the earlier Mixing.ChaconHeightConsequences certificate. -/

section

namespace LightMixing

open MeasureTheory Filter Set Mixing
open scoped Classical ENNReal Topology

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

/-- The polynomial variable records the integer spacer count. -/
theorem chaconPolynomial_coeff (m k : ℕ) (hk : k ≤ m) :
    (chaconPolynomial m).coeff k = chaconSpacerProbability m k := by
  simp only [chaconPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk), ite_true, chaconSpacerProbability]

theorem chaconSpacerProbability_one_zero : chaconSpacerProbability 1 0 = 1/2 := by
  rw [← chaconPolynomial_coeff 1 0 (by decide), chaconPolynomial_one, Polynomial.coeff_C_mul]
  norm_num

theorem chaconSpacerProbability_one_one : chaconSpacerProbability 1 1 = 1/2 := by
  rw [← chaconPolynomial_coeff 1 1 (by decide), chaconPolynomial_one, Polynomial.coeff_C_mul]
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
  norm_num

private theorem injective_chaconHeightTime_one : Function.Injective (chaconHeightTime 1) := by
  have ht : StrictMono chaconTowerHeight := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [chaconTowerHeight]
    omega
  intro n k h
  apply ht.injective
  have he := congrArg Multiplicative.toAdd h
  change (↑(1 * chaconTowerHeight n) : ℤ) = ↑(1 * chaconTowerHeight k) at he
  simp only [one_mul] at he
  exact Int.ofNat_inj.mp he


theorem chacon_height_half (f : Lp ℂ 2 chaconTowerSystem.measure) :
    chaconHeightPolynomialOperator 1 f =
      (1/2 : ℝ) • f +
      (1/2 : ℝ) • chaconTowerSystem.koopmanRep (Multiplicative.ofAdd (-1)) f := by
  simp only [chaconHeightPolynomialOperator, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, add_apply, smul_apply, chaconSpacerProbability_one_zero, chaconSpacerProbability_one_one,
    Nat.cast_zero, Nat.cast_one, neg_zero, show Multiplicative.ofAdd (0 : ℤ) = 1 by rfl, map_one]
  rfl

/-- The limit along heights plus one, with the convention of equation (5.1). -/
theorem chacon_height_succ (v w : Lp ℂ 2 chaconTowerSystem.measure) :
    Tendsto (fun n ↦ inner ℂ v (chaconTowerSystem.koopmanRep
      (chaconHeightTime 1 n * Multiplicative.ofAdd 1) w)) atTop
      (𝓝 (inner ℂ v ((1/2 : ℝ) • w +
        (1/2 : ℝ) • chaconTowerSystem.koopmanRep (Multiplicative.ofAdd 1) w))) := by
  let U := chaconTowerSystem.koopmanRep
  have h := tendsto_chaconHeight_koopman_coeff 1 v (U (Multiplicative.ofAdd 1) w)
  have hunit : U (Multiplicative.ofAdd (-1)) (U (Multiplicative.ofAdd 1) w) = w := by
    change (U (Multiplicative.ofAdd (-1)) * U (Multiplicative.ofAdd 1)) w = _
    rw [← map_mul, show Multiplicative.ofAdd (-1 : ℤ) * Multiplicative.ofAdd 1 = 1 by decide,
      map_one]
    rfl
  rw [chacon_height_half, hunit, add_comm] at h
  simp only [map_mul]
  exact h

/-- The classical tower has a free ultrafilter along which its weak limit
is a finite average of translations. -/
theorem chacon_free_polynomial :
    ∃ p ∈ freeUltrafilters (Multiplicative ℤ), ∀ f,
      ultrafilterOperator chaconTowerSystem.koopmanRep p f =
        ∑ i ∈ ({0,-1} : Finset ℤ), (1/2 : ℝ) •
          chaconTowerSystem.koopmanRep (Multiplicative.ofAdd i) f := by
  let q : Ultrafilter ℕ := Ultrafilter.of atTop
  let p := q.map (chaconHeightTime 1)
  have hq : (q : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine ⟨p, ?_, ?_⟩
  · change (p : Filter (Multiplicative ℤ)) ≤ cofinite
    refine (Filter.map_mono hq).trans ?_
    change Tendsto (chaconHeightTime 1) atTop cofinite
    simpa only [Nat.cofinite_eq_atTop] using injective_chaconHeightTime_one.tendsto_cofinite
  · intro f
    rw [show p = q.map (chaconHeightTime 1) by rfl, ultrafilterOperator_chaconHeight 1 q hq,
      chacon_height_half, Finset.sum_insert (by decide : (0 : ℤ) ∉ ({-1} : Finset ℤ)),
      Finset.sum_singleton, show Multiplicative.ofAdd (0 : ℤ) = 1 by rfl, map_one]
    rfl

theorem chacon_isSupportGenerated :
    chaconTowerSystem.IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) := by
  obtain ⟨p,hp,hlim⟩ := chacon_free_polynomial
  exact lemma5_1 _ chacon_ae_free hp {0,-1} (by simp)
    (fun _ ↦ 1/2) (by intros; norm_num) hlim

theorem chacon_not_light : ¬ chaconTowerSystem.IsLightlyMixing := by
  obtain ⟨p,hp,hlim⟩ := chacon_free_polynomial
  exact not_light_of_polynomial _ chacon_ae_free hp {0,-1} (by simp) (fun _ ↦ 1/2) hlim

end LightMixing
end

/-! ## LightMixing.ExamplesMild -/

/-! # A criterion for mild mixing via a contracting factor in each nonzero limit -/

section

namespace LightMixing

open Mixing Filter
open scoped Mixing Topology InnerProductSpace

/-- If every nonzero escaping weak limit factors through a commuting
operator whose adjoint powers converge strongly to zero, then the
representation is mildly mixing. -/
theorem mild_of_decay_factor {G H : Type*} [CommGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : G →* (H ≃ₗᵢ[ℂ] H))
    (hdec : ∀ p ∈ freeUltrafilters G, ultrafilterOperator U p ≠ 0 →
      ∃ (D : H →L[ℂ] H) (q : Ultrafilter G),
        ultrafilterOperator U p = D * ultrafilterOperator U q ∧
        ∀ x : H, Tendsto (fun n : ℕ ↦ (star (D ^ n)) x) atTop (𝓝 0)) :
    IsMildlyMixing U := by
  rintro x ⟨g,hg,hx⟩
  obtain ⟨p,hp,hfix⟩ := exists_freeIdempotent_fixed_of_rigidAlong U g hg x hx
  by_cases hz : ultrafilterOperator U p = 0
  · rw [hz, zero_apply] at hfix
    exact hfix.symm
  obtain ⟨D,q,he,hd⟩ := hdec p hp.1 hz
  let y (n : ℕ) := (ultrafilterOperator U q ^ n) x
  have hy (n : ℕ) : ultrafilterOperator U p (y n) = y n := by
    have hc := (ultrafilterOperator_commute_pair U p q).pow_right n
    change (ultrafilterOperator U p * (ultrafilterOperator U q ^ n)) x = _
    rw [hc.eq, mul_apply_eq_comp,hfix]
  have hys (n : ℕ) : y (n+1) = ultrafilterOperator U q (y n) := by
    unfold y
    rw [pow_succ', mul_apply_eq_comp]
  have hn (n : ℕ) : ‖y n‖ ≤ ‖x‖ := by
    induction n with
    | zero => simp [y]
    | succ n ih =>
      rw [hys]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (ultrafilterOperator_norm_le_one U q)).trans ih)
  have hrep (n : ℕ) : (D ^ n) (y n) = x := by
    induction n with
    | zero => simp [y]
    | succ n ih =>
      have hn := hy n
      rw [he, mul_apply_eq_comp] at hn
      rw [pow_succ, mul_apply_eq_comp, hys, hn, ih]
  have ht := (hd x).norm.mul_const ‖x‖
  simp only [norm_zero, zero_mul] at ht
  have hle (n : ℕ) : ‖⟪x,x⟫_ℂ‖ ≤ ‖(star (D ^ n)) x‖ * ‖x‖ := by
    calc
      _ = ‖⟪x,(D ^ n) (y n)⟫_ℂ‖ := by rw [hrep]
      _ = ‖⟪(star (D ^ n)) x,y n⟫_ℂ‖ := by rw [← ContinuousLinearMap.adjoint_inner_left]; rfl
      _ ≤ _ := (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hn n) (norm_nonneg _))
  exact inner_self_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle) (norm_nonneg _)))

end LightMixing
end

/-! ## LightMixing.DegreeRigidity -/

/-! # Escaping limits and the partial rigidity constant -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology

namespace LightMixing

variable {G X ι : Type*} [MeasurableSpace X] [Fintype ι]

/-- Cauchy--Schwarz gives the explicit lower bound for the rigidity constant. -/
theorem degree_weight_bound [Nonempty ι] (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    (1 : ℝ) / Fintype.card ι ≤ ∑ i, w i ^ 2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun _ ↦ (1 : ℝ))
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  simpa [hw] using hc

section General

variable [Group G]

/-- Weak convergence of the finite convex combination, tested on measurable rectangles. -/
def FiniteRectangleLimit (T : Mixing.System G X) (p : Ultrafilter G)
    (w : ι → ℝ) (S : ι → X → X) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun g ↦ T.measure.real (A ∩ T.act g ⁻¹' B)) (p : Filter G)
      (𝓝 (∑ i, w i * T.measure.real (A ∩ S i ⁻¹' B)))

/-- Evaluating the escaping product ultrafilter on an event correlation
gives the full double sum. This form works also for nonabelian groups. -/
theorem FiniteRectangleLimit.difference {T : Mixing.System G X} {p : Ultrafilter G}
    {w : ι → ℝ} {S : ι → X → X} (h : FiniteRectangleLimit T p w S)
    (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun g ↦ T.measure.real (A ∩ T.act g ⁻¹' B))
      ((p * inverseUltrafilter p : Ultrafilter G) : Filter G)
      (𝓝 (∑ i, w i * ∑ j, w j * T.measure.real (S i ⁻¹' A ∩ S j ⁻¹' B))) := by
  have outer : Tendsto (fun b ↦ ∑ i, w i * T.measure.real (S i ⁻¹' A ∩ T.act b ⁻¹' B))
      (p : Filter G)
      (𝓝 (∑ i, w i * ∑ j, w j * T.measure.real (S i ⁻¹' A ∩ S j ⁻¹' B))) := by
    apply tendsto_finsetSum
    exact fun i _ ↦ tendsto_const_nhds.mul (h _ _ ((hS i).measurable hA) hB)
  rw [tendsto_def]
  intro D hD
  obtain ⟨V, hsub, hopen, hV⟩ := mem_nhds_iff.mp hD
  change ∀ᶠ g in ((p * inverseUltrafilter p : Ultrafilter G) : Filter G),
    T.measure.real (A ∩ T.act g ⁻¹' B) ∈ D
  rw [Ultrafilter.eventually_mul]
  filter_upwards [outer.eventually (hopen.mem_nhds hV)] with b hb
  rw [inverseUltrafilter, Ultrafilter.coe_map, eventually_map]
  have inner := h _ _ ((T.preserves b).measurable hB) hA
  have hh : (∑ i, w i * T.measure.real (T.act b ⁻¹' B ∩ S i ⁻¹' A)) ∈ V := by
    simp only [inter_comm (T.act b ⁻¹' B)]
    exact hb
  filter_upwards [inner.eventually (hopen.mem_nhds hh)] with a ha
  apply hsub
  rw [← (T.preserves a).measureReal_preimage
    (hA.inter ((T.preserves (b * a⁻¹)).measurable hB)).nullMeasurableSet,
    preimage_inter, ← preimage_comp, ← T.act_mul, inv_mul_cancel_right, inter_comm]
  exact ha

/-- Proposition 4.1, partial rigidity, in a form independent of commutativity.
The ultrafilter is common to all events. -/
theorem FiniteRectangleLimit.partial_rigidity {T : Mixing.System G X} {p : Ultrafilter G}
    {w : ι → ℝ} {S : ι → X → X} (h : FiniteRectangleLimit T p w S)
    (hp : p ∈ freeUltrafilters G) (hw : ∀ i, 0 < w i)
    (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure) :
    ∃ q ∈ freeUltrafilters G, ∀ A : Set X, MeasurableSet A →
      ∃ c : ℝ, Tendsto (fun g ↦ T.measure.real (A ∩ T.act g ⁻¹' A)) (q : Filter G) (𝓝 c) ∧
        (∑ i, w i ^ 2) * T.measure.real A ≤ c := by
  have hp' : inverseUltrafilter p ∈ freeUltrafilters G := by
    change ((inverseUltrafilter p : Ultrafilter G) : Filter G) ≤ cofinite
    rw [inverseUltrafilter, Ultrafilter.coe_map]
    exact (inv_injective.tendsto_cofinite).mono_left hp
  refine ⟨p * inverseUltrafilter p, mul_mem_freeUltrafilters hp',
    fun A hA ↦ ⟨_, h.difference hS hA hA, ?_⟩⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  have hdiag := Finset.single_le_sum
    (f := fun j ↦ w j * T.measure.real (S i ⁻¹' A ∩ S j ⁻¹' A))
    (fun j _ ↦ mul_nonneg (hw j).le measureReal_nonneg) (Finset.mem_univ i)
  rw [inter_self, (hS i).measureReal_preimage hA.nullMeasurableSet] at hdiag
  exact hdiag

end General

section Abelian

variable [CommGroup G]

/-- Pass from the Koopman WOT limit to rectangle convergence. -/
theorem finiteRectangleLimit_of_operator (T : Mixing.System G X) (p : Ultrafilter G)
    (w : ι → ℝ) (S : ι → X → X) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ f, ultrafilterOperator T.koopmanRep p f =
      ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f) :
    FiniteRectangleLimit T p w S := by
  intro A B hA hB
  have hc := (Complex.continuous_re.tendsto _).comp
    (tendsto_ultrafilterOperator_coeff T.koopmanRep p (eventVector T hA) (eventVector T hB))
  simp only [Function.comp_def, koopman_event_coeff, Complex.ofReal_re, hlim, inner_sum,
    Complex.re_sum] at hc
  have he (i : ι) :
      (inner ℂ (eventVector T hA)
        (w i • Lp.compMeasurePreserving (S i) (hS i) (eventVector T hB))).re =
        w i * T.measure.real (A ∩ S i ⁻¹' B) := by
    rw [inner_smul_right_eq_smul, eventVector, eventVector,
      Lp.indicatorConstLp_compMeasurePreserving, L2.inner_indicatorConstLp_one_indicatorConstLp_one,
      Complex.smul_re]
    rfl
  simp only [he] at hc
  exact hc

theorem FiniteRectangleLimit.isPartiallyRigidAlong {T : Mixing.System G X} {p : Ultrafilter G}
    {w : ι → ℝ} {S : ι → X → X} (h : FiniteRectangleLimit T p w S)
    (hp : p ∈ freeUltrafilters G) (hw : ∀ i, 0 < w i)
    (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure) :
    ∃ q ∈ freeUltrafilters G, T.IsPartiallyRigidAlong q (∑ i, w i ^ 2) := by
  obtain ⟨q,hq,ha⟩ := h.partial_rigidity hp hw hS
  refine ⟨q,hq,?_⟩
  intro A hA
  obtain ⟨c,hc,hbound⟩ := ha A hA
  have he := (Complex.continuous_re.tendsto _).comp
    (tendsto_ultrafilterOperator_coeff T.koopmanRep q (eventVector T hA) (eventVector T hA))
  simp only [Function.comp_def, koopman_event_coeff, Complex.ofReal_re] at he
  exact hbound.trans_eq (tendsto_nhds_unique hc he)

end Abelian

end LightMixing
end

/-! ## LightMixing.DegreeSequence -/

/-! # Passing from a free ultrafilter to one escaping sequence for all events -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology ENNReal symmDiff

namespace LightMixing

variable {G X ι : Type*} [Group G] [MeasurableSpace X] {T : Mixing.System G X}

/-- Partial rigidity in the sequence form used in the manuscript. -/
def PartialRigiditySequence (T : Mixing.System G X) (a : ℝ) : Prop :=
  ∃ g : ℕ → G, Tendsto g atTop cofinite ∧
    ∀ A : Set X, MeasurableSet A →
      a * T.measure.real A ≤ liminf (fun n ↦ T.measure.real (A ∩ T.act (g n) ⁻¹' A)) atTop

private theorem diagonal_approx (g : G) {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    T.measure.real (B ∩ T.act g ⁻¹' B) ≤
      T.measure.real (A ∩ T.act g ⁻¹' A) + 2 * T.measure.real (A ∆ B) := by
  have hsub : B ∩ T.act g ⁻¹' B ⊆ (A ∩ T.act g ⁻¹' A) ∪
      ((A ∆ B) ∪ T.act g ⁻¹' (A ∆ B)) := by
    intro x hx
    simp only [mem_inter_iff, mem_preimage, mem_union, mem_symmDiff] at hx ⊢
    tauto
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add le_rfl
  refine (measureReal_union_le _ _).trans ?_
  rw [(T.preserves g).measureReal_preimage (hA.symmDiff hB).nullMeasurableSet, two_mul]

variable [Countable G] [StandardBorelSpace X]

/-- The escaping sequence is independent of the measurable set. We diagonalize on a
measure-dense family, then extend by a uniform symmetric difference estimate. -/
theorem partialRigiditySequence_of_ultrafilter {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ A : Set X, MeasurableSet A →
      ∃ c : ℝ, Tendsto (fun g ↦ T.measure.real (A ∩ T.act g ⁻¹' A)) (p : Filter G) (𝓝 c) ∧
        a * T.measure.real A ≤ c) :
    PartialRigiditySequence T a := by
  obtain ⟨D,hcount,hd⟩ := exists_countable_measureDense T.measure
  let _ := hcount.to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat G
  let _ : (cofinite : Filter G).IsCountablyGenerated := by
    rw [← he.comap_cofinite_eq, Nat.cofinite_eq_atTop]
    infer_instance
  let r : D → G → ℝ := fun B g ↦ T.measure.real (B.val ∩ T.act g ⁻¹' B.val)
  have hl (B : D) : ∃ c : ℝ, Tendsto (r B) (p : Filter G) (𝓝 c) ∧
      a * T.measure.real B.val ≤ c := h _ (hd.measurable _ B.property)
  choose c hc hb using hl
  let L : Filter G := cofinite ⊓ ⨅ B : D, comap (r B) (𝓝 (c B))
  have hpL : (p : Filter G) ≤ L := le_inf hp <| le_iInf fun B ↦ (hc B).le_comap
  let _ : NeBot L := neBot_of_le hpL
  obtain ⟨g,hg⟩ := Filter.exists_seq_tendsto L
  refine ⟨g, hg.mono_right inf_le_left, fun A hA ↦ ?_⟩
  have hr (B : D) : Tendsto (r B ∘ g) atTop (𝓝 (c B)) :=
    tendsto_comap.comp (hg.mono_right (inf_le_right.trans (iInf_le _ B)))
  apply le_of_forall_lt
  intro b hba
  obtain ⟨b',hbb',hb'⟩ := exists_between hba
  have hp2 : 0 < a + 2 := by linarith
  obtain ⟨B,hBD,he⟩ := hd.approx A hA (measure_ne_top _ _)
    ((a * T.measure.real A - b') / (a + 2)) (div_pos (sub_pos.mpr hb') hp2)
  have hδ : T.measure.real (A ∆ B) < (a * T.measure.real A - b') / (a + 2) := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr he
    rwa [ENNReal.toReal_ofReal (div_pos (sub_pos.mpr hb') hp2).le] at hh
  have hAB : T.measure.real A ≤ T.measure.real B + T.measure.real (A ∆ B) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    simp only [mem_union, mem_symmDiff]
    tauto
  have hlt : b' + 2 * T.measure.real (A ∆ B) < c ⟨B,hBD⟩ := by
    apply lt_of_lt_of_le _ (hb ⟨B,hBD⟩)
    change _ < a * T.measure.real B
    linarith [(lt_div_iff₀ hp2).mp hδ, mul_le_mul_of_nonneg_left hAB ha]
  refine hbb'.trans_le (le_liminf_of_le ?_ ?_)
  · exact isCoboundedUnder_ge_of_le _ (x := T.measure.real A)
      (fun n ↦ measureReal_mono inter_subset_left)
  · filter_upwards [(hr ⟨B,hBD⟩).eventually (Ioi_mem_nhds hlt)] with n hn
    change b' + 2 * T.measure.real (A ∆ B) < T.measure.real (B ∩ T.act (g n) ⁻¹' B) at hn
    exact (lt_of_lt_of_le hn (diagonal_approx (T := T) (g n) hA
      (hd.measurable B hBD))).le |> le_of_add_le_add_right

theorem FiniteRectangleLimit.partialRigiditySequence [Fintype ι] {p : Ultrafilter G}
    {w : ι → ℝ} {S : ι → X → X} (h : FiniteRectangleLimit T p w S)
    (hp : p ∈ freeUltrafilters G) (hw : ∀ i, 0 < w i)
    (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure) :
    PartialRigiditySequence T (∑ i, w i ^ 2) := by
  obtain ⟨q,hq,hh⟩ := h.partial_rigidity hp hw hS
  exact partialRigiditySequence_of_ultrafilter hq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hh

end LightMixing
end

/-! ## LightMixing.ExamplesPower -/

/-! # Countable independent powers

We use free idempotent ultrafilters to prove mild mixing, reducing the problem
to multiplication of ordinary rectangle probabilities. -/

section
noncomputable section

namespace LightMixing

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology ENNReal

variable {G X : Type*} [CommGroup G] [m : MeasurableSpace X]

/-- Testing a correlation limit on a generating π-system suffices. -/
theorem mixing_on_pi_system (S : Mixing.System G X) (p : Ultrafilter G)
    (D : Set (Set X)) (hD : m = MeasurableSpace.generateFrom D) (hpi : IsPiSystem D)
    (ht : ∀ A ∈ D, ∀ B ∈ D, Tendsto
      (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) (p : Filter G)
      (𝓝 (S.measure.real A * S.measure.real B))) :
    ∀ A B : Set X, MeasurableSet A → MeasurableSet B → Tendsto
      (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) (p : Filter G)
      (𝓝 (S.measure.real A * S.measure.real B)) := by
  have hmeas : ∀ A ∈ D, MeasurableSet A :=
    fun _ hA ↦ ((MeasurableSpace.generateFrom_le_iff m).mp hD.ge) hA
  have extend (q : Ultrafilter G) {B : Set X} (hB : MeasurableSet B)
      (ht' : ∀ A ∈ D, (∫ x in A, S.eventLimit q hB x ∂S.measure) =
        S.measure.real A * S.measure.real B) :
      ∀ A, MeasurableSet A → (∫ x in A, S.eventLimit q hB x ∂S.measure) =
        S.measure.real A * S.measure.real B := by
    have he (A : Set X) : (∫ _ in A, S.measure.real B ∂S.measure) =
        S.measure.real A * S.measure.real B := by rw [setIntegral_const, smul_eq_mul]
    simp_rw [← he]
    refine MeasurableSpace.induction_on_inter hD hpi (by simp)
      (fun A hA ↦ (ht' A hA).trans (he A).symm) ?_ ?_
    · intro A hA ih
      rw [setIntegral_compl hA (S.integrable_eventLimit q hB),
        setIntegral_compl hA (integrable_const _), S.integral_eventLimit q hB, ih]
      simp
    · intro f hdis hf ih
      rw [integral_iUnion hf hdis (S.integrable_eventLimit q hB).integrableOn,
        integral_iUnion hf hdis (integrable_const _).integrableOn]
      exact tsum_congr ih
  intro A B hA hB
  rw [← extend p hB ?_ A hA]
  · exact S.tendsto_eventLimit p hA hB
  intro C hC
  rw [S.setIntegral_eventLimit_flip p (hmeas _ hC) hB, mul_comm]
  refine extend (inverseUltrafilter p) (hmeas _ hC) ?_ B hB
  intro E hE
  rw [← S.setIntegral_eventLimit_flip p (hmeas _ hC) (hmeas _ hE), mul_comm]
  exact tendsto_nhds_unique (S.tendsto_eventLimit p (hmeas _ hC) (hmeas _ hE)) (ht C hC E hE)

variable (S : Mixing.System G X)

/-- The independent joining of countably many copies of the given system. -/
theorem powerJoining : IsFamilyJoining (X := fun _ : ℕ ↦ X) (fun _ ↦ S)
    (Measure.infinitePi (fun _ : ℕ ↦ S.measure)) := by
  refine ⟨inferInstance, fun i ↦ ⟨measurable_pi_apply i, Measure.infinitePi_map_eval _ i⟩,
    fun g ↦ ⟨Measurable.of_eval (fun i ↦ (S.preserves g).measurable.comp
      (measurable_pi_apply i)), ?_⟩⟩
  rw [Measure.infinitePi_map_pi _ (f := fun _ : ℕ ↦ S.act g)
    (fun _ ↦ (S.preserves g).measurable)]
  simp only [(S.preserves g).map_eq]

def independentPower : Mixing.System G (ℕ → X) := (powerJoining S).system

theorem independentPower_generated {P : Set (Ultrafilter G)} (h : S.IsSupportGenerated P) :
    (independentPower S).IsSupportGenerated P :=
  (powerJoining S).isSupportGenerated (fun _ ↦ h)

theorem independentPower_box (s : Finset ℕ) (A : ℕ → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    (independentPower S).measure.real (Set.pi s A) = ∏ i ∈ s, S.measure.real (A i) := by
  change ((Measure.infinitePi (fun _ : ℕ ↦ S.measure)) (Set.pi s A)).toReal = _
  rw [Measure.infinitePi_pi _ (fun i _ ↦ hA i), ENNReal.toReal_prod]
  rfl

theorem independentPower_inter (g : G) (s : Finset ℕ)
    (A B : ℕ → Set X) (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i)) :
    (independentPower S).measure.real (Set.pi s A ∩
      (independentPower S).act g ⁻¹' Set.pi s B) =
      ∏ i ∈ s, S.measure.real (A i ∩ S.act g ⁻¹' B i) := by
  have he : (independentPower S).act g ⁻¹' Set.pi s B =
      Set.pi s (fun i ↦ S.act g ⁻¹' B i) := by ext x; rfl
  rw [he, ← Set.pi_inter_distrib]
  exact independentPower_box S s _ (fun i ↦ (hA i).inter ((S.preserves g).measurable (hB i)))

private theorem enlarge_box {s t : Finset ℕ} (hst : s ⊆ t)
    (A : ℕ → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    ∃ B : ℕ → Set X, (∀ i, MeasurableSet (B i)) ∧ Set.pi s A = Set.pi t B := by
  refine ⟨fun i ↦ if i ∈ s then A i else univ, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hA i
    · exact .univ
  · ext f
    constructor
    · intro hf i _
      dsimp only
      split_ifs with hi
      · exact hf i hi
      · exact mem_univ _
    · intro hf i hi
      simpa only [ite_eq_left (show i ∈ s from hi)] using hf i (hst hi)

theorem independentPower_mixing {P : Set (Ultrafilter G)} (h : S.IsUMixing P) :
    (independentPower S).IsUMixing P := by
  rw [Mixing.System.isUMixing_iff_events] at h ⊢
  intro p hp
  refine mixing_on_pi_system _ p _ (generateFrom_squareCylinders (α := fun _ : ℕ ↦ X)).symm
    (isPiSystem_squareCylinders (fun _ _ hU _ hV _ ↦ MeasurableSet.inter hU hV) (fun _ ↦ MeasurableSet.univ)) ?_
  rintro _ ⟨s,A,hA,rfl⟩ _ ⟨t,B,hB,rfl⟩
  obtain ⟨C,hC,hAC⟩ := enlarge_box (Finset.subset_union_left (s₁ := s) (s₂ := t))
    A (fun i ↦ hA i (mem_univ _))
  obtain ⟨D,hD,hBD⟩ := enlarge_box (Finset.subset_union_right (s₁ := s) (s₂ := t))
    B (fun i ↦ hB i (mem_univ _))
  rw [hAC, hBD, independentPower_box _ _ _ hC, independentPower_box _ _ _ hD,
    ← Finset.prod_mul_distrib]
  simp only [independentPower_inter _ _ _ _ _ hC hD]
  exact tendsto_finsetProd _ (fun i _ ↦ h p hp _ _ (hC i) (hD i))

theorem independentPower_mild [Countable G] (hm : IsMildlyMixing S.koopmanZeroRep) :
    IsMildlyMixing (independentPower S).koopmanZeroRep := by
  rw [isMildlyMixing_iff_isUMixing_freeIdempotents] at hm ⊢
  exact independentPower_mixing S hm

end LightMixing
end
end

/-! ## LightMixing.ExamplesNonrigidity -/

/-! # Absence of partial rigidity of countable independent powers

A single nontrivial event suffices. Its diagonal correlation has a strict
deficit at every free ultrafilter, and for an n-coordinate box the ratio
of that correlation to the mass is raised to the nth power. -/

section

namespace LightMixing

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology ENNReal

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] (S : Mixing.System G X)

/-- A sequence witnessing partial rigidity also gives one free ultrafilter
witnessing it on all events. -/
theorem partialRigidityUltrafilter_of_sequence {a : ℝ} (h : PartialRigiditySequence S a) :
    ∃ p ∈ freeUltrafilters G, S.IsPartiallyRigidAlong p a := by
  obtain ⟨g,hg,h⟩ := h
  let q : Ultrafilter ℕ := Ultrafilter.of atTop
  have hq : (q : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let p := q.map g
  refine ⟨p, (Filter.map_mono hq).trans hg, ?_⟩
  intro A hA
  have ht : Tendsto g (q : Filter ℕ) (p : Filter G) := le_rfl
  rw [← S.setIntegral_eventLimit p hA hA]
  refine (h A hA).trans (liminf_le_of_le
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ measureReal_nonneg)) ?_)
  exact fun _ hb ↦ ge_of_tendsto ((S.tendsto_eventLimit p hA hA).comp ht) (hb.filter_mono hq)

variable [Countable G]

/-- Every nonconstant indicator loses a positive amount of its diagonal
correlation in an escaping limit of a mildly mixing system. -/
theorem strict_event_return (hm : IsMildlyMixing S.koopmanZeroRep)
    {A : Set X} (hA : MeasurableSet A)
    (ha : 0 < S.measure.real A) (hb : S.measure.real A < 1)
    (p : Ultrafilter G) (hp : p ∈ freeUltrafilters G) :
    (∫ x in A, S.eventLimit p hA x ∂S.measure) < S.measure.real A := by
  let v := Mixing.center S.measure (eventVector S hA)
  have hcoeff (g : G) :
      S.measure.real (A ∩ S.act g ⁻¹' A) =
        (inner ℂ v (S.koopmanZeroRep g v)).re + S.measure.real A ^ 2 := by
    have h := S.koopman_coeff_eq g (eventVector S hA) (eventVector S hA)
    rw [koopman_event_coeff, inner_constantOne_left, integral_eventVector,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul] at h
    simpa only [Complex.ofReal_re, Complex.add_re, pow_two] using congrArg Complex.re h
  have hvar : S.measure.real A = ‖v‖ ^ 2 + S.measure.real A ^ 2 := by
    have h := hcoeff 1
    rw [S.act_one, preimage_id, inter_self, map_one] at h
    change _ = (inner ℂ v v).re + _ at h
    have he : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rwa [he] at h
  have hv : v ≠ 0 := by
    intro hv
    rw [hv, norm_zero] at hvar
    nlinarith
  let w := ultrafilterOperator S.koopmanZeroRep p v
  have hw : ‖w‖ < ‖v‖ := lemma3_2 S hm p hp v hv
  have ht : Tendsto (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' A)) (p : Filter G)
      (𝓝 ((inner ℂ v w).re + S.measure.real A ^ 2)) := by
    simp only [hcoeff]
    exact ((Complex.continuous_re.tendsto _).comp
      (tendsto_ultrafilterOperator_coeff S.koopmanZeroRep p v v)).add_const _
  rw [tendsto_nhds_unique (S.tendsto_eventLimit p hA hA) ht]
  calc
    _ ≤ ‖v‖ * ‖w‖ + S.measure.real A ^ 2 := add_le_add_left
      ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)) _
    _ < ‖v‖ ^ 2 + S.measure.real A ^ 2 := by
      rw [pow_two ‖v‖]
      exact add_lt_add_left (mul_lt_mul_of_pos_left hw (norm_pos_iff.mpr hv)) _
    _ = _ := hvar.symm

theorem independentPower_not_partiallyRigidAlong (hm : IsMildlyMixing S.koopmanZeroRep)
    {A : Set X} (hA : MeasurableSet A)
    (ha : 0 < S.measure.real A) (hb : S.measure.real A < 1)
    (p : Ultrafilter G) (hp : p ∈ freeUltrafilters G)
    {a : ℝ} (ha' : 0 < a) :
    ¬ (independentPower S).IsPartiallyRigidAlong p a := by
  intro h
  let c := ∫ x in A, S.eventLimit p hA x ∂S.measure
  have hc : c < S.measure.real A := strict_event_return S hm hA ha hb p hp
  have h₀ : 0 ≤ c := ge_of_tendsto (S.tendsto_eventLimit p hA hA)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h₀ ha.le)
    ((div_lt_one ha).mpr hc)
  refine ha'.not_ge (ge_of_tendsto ht (Eventually.of_forall fun n ↦ ?_))
  let B := Set.pi (↑(Finset.range n) : Set ℕ) (fun _ ↦ A)
  have hB : MeasurableSet B :=
    MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ ↦ hA)
  have hpow : Tendsto (fun g ↦ (independentPower S).measure.real
      (B ∩ (independentPower S).act g ⁻¹' B)) (p : Filter G) (𝓝 (c ^ n)) := by
    simp only [B, independentPower_inter S _ _ _ _ (fun _ ↦ hA) (fun _ ↦ hA),
      Finset.prod_const, Finset.card_range]
    exact (S.tendsto_eventLimit p hA hA).pow n
  have hh := h B hB
  rw [← (independentPower S).setIntegral_eventLimit p hB hB, tendsto_nhds_unique
    ((independentPower S).tendsto_eventLimit p hB hB) hpow] at hh
  simp only [B, independentPower_box S _ _ (fun _ ↦ hA), Finset.prod_const, Finset.card_range] at hh
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos ha n)).mpr hh

/-- The countable products proposition. Nontriviality means the existence
of a measurable event of probability strictly between zero and one. -/
theorem independentPower_properties
    (htr : ∃ A : Set X, MeasurableSet A ∧ 0 < S.measure.real A ∧ S.measure.real A < 1)
    (hm : IsMildlyMixing S.koopmanZeroRep)
    (hH : S.IsSupportGenerated (freeUltrafilters G)) :
    IsMildlyMixing (independentPower S).koopmanZeroRep ∧
    (independentPower S).IsSupportGenerated (freeUltrafilters G) ∧
    ∀ a : ℝ, 0 < a → ¬ PartialRigiditySequence (independentPower S) a := by
  obtain ⟨A,hA,ha,hb⟩ := htr
  refine ⟨independentPower_mild S hm, independentPower_generated S hH, ?_⟩
  intro a ha' h
  obtain ⟨p,hp,hp'⟩ := partialRigidityUltrafilter_of_sequence _ h
  exact independentPower_not_partiallyRigidAlong S hm hA ha hb p hp ha' hp'

end LightMixing
end

/-! ## LightMixing.ExamplesChaconMild -/

/-! # Mild mixing and the countable independent power of the classical Chacon system -/

section

namespace LightMixing

open Mixing Filter MeasureTheory Set

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

/-- Every nonzero free limit on the mean-zero Koopman subspace contains
a signed positive-height factor. Repeating that factor forces decay. -/
theorem chacon_mild : IsMildlyMixing chaconTowerSystem.koopmanZeroRep := by
  apply mild_of_decay_factor
  intro p hp hn
  obtain ⟨b,m,q,hm,he⟩ := chaconHeightExtraction_verified p hp hn
  refine ⟨chaconDecayOperator b m,q,he,?_⟩
  intro x
  let l (n : ℕ) := List.replicate n (b,m)
  have hpos : ∀ n j, j ∈ l n → 0 < j.2 := by
    intro n j hj
    have hj' := (List.mem_replicate.mp hj).2
    rw [hj']
    exact hm
  have hlen : Tendsto (fun n ↦ (l n).length) atTop atTop := by
    simp only [l,List.length_replicate]
    exact tendsto_id
  simpa only [chaconDecayProduct,l,List.map_replicate,List.prod_replicate] using
    tendsto_chaconDecayProduct_adjoint_zero l hpos hlen x


theorem chacon_nontrivial :
    ∃ A : Set (ChaconOdometer × Bool), MeasurableSet A ∧
      0 < chaconTowerSystem.measure.real A ∧ chaconTowerSystem.measure.real A < 1 := by
  have hn := mt chaconTowerSystem.trivialSupport_iff_light.mp chacon_not_light
  unfold Mixing.System.TrivialSupport at hn
  push Not at hn
  obtain ⟨A,hA,hp,hq⟩ := hn
  have h : MeasurableSet A := chaconTowerSystem.supportSigma_le _ A hA
  have hpos (B : Set (ChaconOdometer × Bool)) (hb : chaconTowerSystem.measure B ≠ 0) :
      0 < chaconTowerSystem.measure.real B :=
    lt_of_le_of_ne measureReal_nonneg
      (Ne.symm <| mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hb)
  refine ⟨A,h,hpos _ hp,?_⟩
  have hq' := hpos _ hq
  rw [measureReal_compl h, probReal_univ] at hq'
  exact sub_pos.mp hq'

/-- The countable independent power of classical Chacon satisfies all
three conclusions of the countable products proposition. -/
theorem chacon_countablePower :
    IsMildlyMixing (independentPower chaconTowerSystem).koopmanZeroRep ∧
    (independentPower chaconTowerSystem).IsSupportGenerated
      (freeUltrafilters (Multiplicative ℤ)) ∧
    ∀ a : ℝ, 0 < a → ¬ PartialRigiditySequence (independentPower chaconTowerSystem) a :=
  independentPower_properties _ chacon_nontrivial chacon_mild chacon_isSupportGenerated

end LightMixing
end
