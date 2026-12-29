module

public import LightMixing.MildExample
public import LightMixing.SignConjugates
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-! ## LightMixing.DegreeCoupling -/

/-! # The finite coupling of the difference limit -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing

variable {G X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} [IsFiniteMeasure μ] {w : ι → ℝ} {S : ι → X ≃ᵐ X}

def differenceGraph (μ : Measure X) (w : ι → ℝ) (S : ι → X ≃ᵐ X) : Measure (X × X) :=
  ∑ ij : ι × ι, ENNReal.ofReal (w ij.1 * w ij.2) • μ.map (fun x ↦ (S ij.1 x,S ij.2 x))

omit [IsFiniteMeasure μ] in
theorem differenceGraph_apply {C : Set (X × X)} (hC : MeasurableSet C) :
    differenceGraph μ w S C = ∑ ij : ι × ι, ENNReal.ofReal (w ij.1 * w ij.2) *
      μ ((fun x ↦ (S ij.1 x,S ij.2 x)) ⁻¹' C) := by
  rw [differenceGraph,Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply
    ((S _).measurable.prodMk (S _).measurable) hC]

instance differenceGraph_finite : IsFiniteMeasure (differenceGraph μ w S) := by
  constructor
  rw [differenceGraph_apply MeasurableSet.univ]
  exact lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr fun _ _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))

theorem differenceGraph_real (hw : ∀ i, 0 < w i)
    {C : Set (X × X)} (hC : MeasurableSet C) :
    (differenceGraph μ w S).real C = ∑ ij : ι × ι, (w ij.1 * w ij.2) *
      μ.real ((fun x ↦ (S ij.1 x,S ij.2 x)) ⁻¹' C) := by
  rw [measureReal_def,differenceGraph_apply hC,ENNReal.toReal_sum (fun _ _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun _ _ ↦
    ENNReal.toReal_ofReal_mul _ _ (mul_pos (hw _) (hw _)).le

/-- The graph law of the chosen differences is the positive finite sum
of the pair maps. It has a common escaping sequence satisfying avoidance. -/
theorem FiniteRectangleLimit.graph_sequence [CommGroup G] [Countable G]
    [StandardBorelSpace X] {T : Mixing.System G X} {p : Ultrafilter G}
    (h : FiniteRectangleLimit T p w (fun i ↦ S i))
    (hp : p ∈ freeUltrafilters G) (hw : ∀ i, 0 < w i)
    (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure) :
    ∃ t : ℕ → G, Tendsto t atTop cofinite ∧
      (∀ (m : ℤ) (g : G), g ≠ 1 → ∀ᶠ n in atTop, t n ^ m ≠ g) ∧
      GraphRectangleLimit T t (differenceGraph T.measure w S) := by
  obtain ⟨t,ht,ha,hl⟩ := h.difference_sequence hp hS
  refine ⟨t,ht,ha,?_⟩
  intro A B hA hB
  rw [differenceGraph_real hw (hA.prod hB), Fintype.sum_prod_type]
  simp only [Finset.mul_sum] at hl
  simp only [mul_assoc]
  exact hl A B hA hB

variable [MeasurableEq X]

theorem differenceGraph_positive_diag [Nonempty ι] (hw : ∀ i, 0 < w i)
    (hS : ∀ i, MeasurePreserving (S i) μ μ) (A : Set X) (hA : MeasurableSet A)
    (ha : 0 < μ.real A) : 0 < diagonalRectangle (differenceGraph μ w S) A A := by
  rw [diagonalRectangle,differenceGraph_real hw ((hA.prod hA).inter
    (measurableSet_eq_fun measurable_fst measurable_snd))]
  apply Finset.sum_pos'
  · exact fun _ _ ↦ mul_nonneg (mul_pos (hw _) (hw _)).le measureReal_nonneg
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨(i,i),Finset.mem_univ _,mul_pos (mul_pos (hw _) (hw _)) ?_⟩
  have he : (fun x ↦ (S i x,S i x)) ⁻¹' (A ×ˢ A ∩ {w | w.1 = w.2}) = S i ⁻¹' A := by
    ext x
    simp
  simp only [he,(hS i).measureReal_preimage hA.nullMeasurableSet]
  exact ha

omit [IsFiniteMeasure μ] in
theorem differenceGraph_pure (w : ι → ℝ) (S : ι → X ≃ᵐ X)
    {B : Set X} (hB : MeasurableSet B)
    (h : ∀ x i j, S i x ∈ B → S j x ∈ B → S i x = S j x) :
    (differenceGraph μ w S).real (B ×ˢ B) = diagonalRectangle (differenceGraph μ w S) B B := by
  rw [diagonalRectangle,measureReal_def,measureReal_def,differenceGraph_apply (hB.prod hB),
    differenceGraph_apply ((hB.prod hB).inter (measurableSet_eq_fun measurable_fst measurable_snd))]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  have he : (fun x ↦ (S i x,S j x)) ⁻¹' (B ×ˢ B ∩ {w | w.1 = w.2}) =
      (fun x ↦ (S i x,S j x)) ⁻¹' (B ×ˢ B) := by
    ext x
    exact ⟨fun hx ↦ hx.1,fun hx ↦ ⟨hx,h x i j hx.1 hx.2⟩⟩
  simp only [he]

end LightMixing
end
end

/-! ## LightMixing.DegreeBoundary -/

/-! # Passing from one sign coboundary to another -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
    {q : Measure (X × X)} {a : ℕ → G}

def signBoundary (T : Mixing.System G X) (b : X → ℝ) (g : G) (x : X) : ℝ :=
  b x * b (T.act g x)

theorem signBoundary_measurable {b : X → ℝ} (hb : Measurable b) (g : G) :
    Measurable (signBoundary T b g) := hb.mul (hb.comp (T.preserves g).measurable)

theorem signBoundary_abs {b : X → ℝ} (hb : ∀ x, |b x| = 1) (g : G) (x : X) :
    |signBoundary T b g x| = 1 := by simp [signBoundary,abs_mul,hb]

theorem sign_square {x : ℝ} (hx : |x| = 1) : x * x = 1 := by
  simpa [hx, sq] using (sq_abs x).symm

theorem signBoundary_cocycle {b : X → ℝ} (hb : ∀ x, |b x| = 1) (g h : G) (x : X) :
    signBoundary T b (g * h) x =
      signBoundary T b g (T.act h x) * signBoundary T b h x := by
  unfold signBoundary
  rw [T.act_mul,Function.comp_apply]
  calc
    _ = (b x * b (T.act g (T.act h x))) * (b (T.act h x) * b (T.act h x)) :=
      by rw [sign_square (hb _),mul_one]
    _ = _ := by ring

theorem signBoundary_integrable {b : X → ℝ} (hb : Measurable b) (hs : ∀ x, |b x| = 1)
    (g : G) : Integrable (signBoundary T b g) T.measure :=
  bounded_sign_integrable (signBoundary_measurable hb g)
    (fun x ↦ (signBoundary_abs hs g x).le)

theorem sign_alternative {x : ℝ} (hx : |x| = 1) : x = 1 ∨ x = -1 := by
  rcases le_total 0 x with h|h
  · exact Or.inl (by rwa [abs_of_nonneg h] at hx)
  · rw [abs_of_nonpos h] at hx
    exact Or.inr (by linarith)

/-- Multiplication by a fixed sign flips precisely the two cross terms. -/
theorem signedRectangle_correction {σ b : X → ℝ} (hm : Measurable σ)
    (hs : ∀ x, |σ x| = 1) (hb : Measurable b) (hu : ∀ x, |b x| = 1)
    (g : G) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let E := {x | b x = 1}
    signedRectangle T g (b * σ) A B = signedRectangle T g σ A B -
      2 * (signedRectangle T g σ (A ∩ E) (B \ E) + signedRectangle T g σ (A \ E) (B ∩ E)) := by
  intro E
  have he : MeasurableSet E := hb (measurableSet_singleton _)
  let R := fun (C D : Set X) ↦ C ∩ T.act g ⁻¹' D
  let f := fun C D ↦ (R C D).indicator (signBoundary T σ g)
  have hh {C D : Set X} (hc : MeasurableSet C) (hd : MeasurableSet D) :
      Integrable (f C D) T.measure :=
    (signBoundary_integrable hm hs g).indicator (hc.inter ((T.preserves g).measurable hd))
  have hrect {C D : Set X} (hc : MeasurableSet C) (hd : MeasurableSet D) :
      signedRectangle T g σ C D = ∫ x, f C D x ∂T.measure :=
    (integral_indicator (hc.inter ((T.preserves g).measurable hd))).symm
  have h₁ := hh (hA.inter he) (hB.diff he)
  have h₂ := hh (hA.diff he) (hB.inter he)
  have hadd : Integrable (fun x ↦ f (A ∩ E) (B \ E) x + f (A \ E) (B ∩ E) x) T.measure :=
    h₁.add h₂
  rw [hrect hA hB, hrect (hA.inter he) (hB.diff he),hrect (hA.diff he) (hB.inter he),
    ← integral_add h₁ h₂, ← integral_const_mul,
    ← integral_sub (hh hA hB) (hadd.const_mul _)]
  unfold signedRectangle
  rw [← integral_indicator (hA.inter ((T.preserves g).measurable hB))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases ha : x ∈ A
  · by_cases hd : T.act g x ∈ B
    · rcases sign_alternative (hu x) with h|h <;>
        rcases sign_alternative (hu (T.act g x)) with h'|h' <;>
        norm_num [R,f,E,signBoundary,ha,hd,h,h'] <;> ring
    · simp [f,R,hd]
  · simp [f,R,ha]

theorem tendsto_signedRectangle_correction {σ : ℕ → X → ℝ}
    (hm : ∀ n, Measurable (σ n)) (hs : ∀ n x, |σ n x| = 1)
    (hl : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n ↦ signedRectangle T (a n) (σ n) A B) atTop (𝓝 (diagonalRectangle q A B)))
    {b : X → ℝ} (hb : Measurable b) (hu : ∀ x, |b x| = 1)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n ↦ signedRectangle T (a n) (b * σ n) A B) atTop (𝓝 (diagonalRectangle q A B)) := by
  let E := {x | b x = 1}
  have he : MeasurableSet E := hb (measurableSet_singleton _)
  have hd {C D : Set X} (h : Disjoint C D) : diagonalRectangle q C D = 0 := by
    have heq : C ×ˢ D ∩ {w | w.1 = w.2} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,heq⟩
      change x = y at heq
      exact disjoint_left.mp h hx (by rwa [heq])
    rw [diagonalRectangle,heq,measureReal_empty]
  have h₁ := hl _ _ (hA.inter he) (hB.diff he)
  have h₂ := hl _ _ (hA.diff he) (hB.inter he)
  rw [hd (C := A ∩ E) (D := B \ E) (Set.disjoint_left.mpr fun x hx hy ↦ hy.2 hx.2)] at h₁
  rw [hd (C := A \ E) (D := B ∩ E) (Set.disjoint_left.mpr fun x hx hy ↦ hx.2 hy.2)] at h₂
  have h₃ := (hl _ _ hA hB).sub ((h₁.add h₂).const_mul (2 : ℝ))
  rw [add_zero,mul_zero,sub_zero] at h₃
  apply h₃.congr'
  exact Eventually.of_forall fun n ↦
    (signedRectangle_correction (T := T) (hm n) (hs n) hb hu (a n) hA hB).symm

end LightMixing
end
end

/-! ## LightMixing.DegreeCocycle -/

/-! # Exact cocycles from summably changing sign coboundaries -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}

/-- Real-valued signs for the two-sheet extension. -/
structure SignCocycle (T : Mixing.System G X) where
  val : G → X → ℝ
  measurable : ∀ g, Measurable (val g)
  abs_eq : ∀ g x, |val g x| = 1
  cocycle : ∀ g h x, val (g*h) x = val g (T.act h x) * val h x

theorem signBoundary_change {σ b : X → ℝ} (hσ : Measurable σ) (hs : ∀ x, |σ x| = 1)
    (g : G) :
    T.measure.real {x | signBoundary T (b * σ) g x ≠ signBoundary T b g x} ≤
      ∫ x, (σ (T.act g x) - σ x) ^ 2 ∂T.measure := by
  let C := {x | σ (T.act g x) ≠ σ x}
  have hm : MeasurableSet C := (measurableSet_eq_fun
    (hσ.comp (T.preserves g).measurable) hσ).compl
  have hsub : {x | signBoundary T (b * σ) g x ≠ signBoundary T b g x} ⊆ C := by
    intro x hx he
    apply hx
    change σ (T.act g x) = σ x at he
    simp only [signBoundary,Pi.mul_apply,he]
    rw [mul_mul_mul_comm, sign_square (hs _), mul_one]
  refine (measureReal_mono hsub).trans ?_
  rw [← integral_indicator_one hm]
  have hi : Integrable (fun x ↦ (σ (T.act g x) - σ x) ^ 2) T.measure := by
    apply (integrable_const (4 : ℝ)).mono'
      (((hσ.comp (T.preserves g).measurable).sub hσ).pow_const 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖(σ (T.act g x) - σ x) ^ 2‖ ≤ (4 : ℝ)
    rcases sign_alternative (hs (T.act g x)) with e|e <;>
      rcases sign_alternative (hs x) with e'|e' <;> norm_num [e,e']
  apply integral_mono ((integrable_const _).indicator hm) hi
  intro x
  rcases sign_alternative (hs (T.act g x)) with e|e <;>
    rcases sign_alternative (hs x) with e'|e' <;> norm_num [C,e,e'] <;>
      change (1 : ℝ) ≤ 4 <;> norm_num

private theorem measurable_eventual_eq {f : ℕ → X → ℝ} (hm : ∀ n, Measurable (f n))
    (r : ℝ) : MeasurableSet {x | ∀ᶠ n in atTop, f n x = r} := by
  simp only [eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro _
  exact hm m (measurableSet_singleton r)

variable [Countable G]

/-- Summable changes imply eventual agreement at every group element on one
conull invariant set. Outside it the cocycle is taken to be trivial. -/
theorem cocycle_of_summable_changes {b : ℕ → X → ℝ}
    (hb : ∀ n, Measurable (b n)) (hu : ∀ n x, |b n x| = 1)
    (hch : ∀ g, Summable (fun n ↦ T.measure.real
      {x | signBoundary T (b (n+1)) g x ≠ signBoundary T (b n) g x})) :
    ∃ c : SignCocycle T, ∀ᵐ x ∂T.measure, ∀ g : G,
      ∀ᶠ n in atTop, signBoundary T (b n) g x = c.val g x := by
  let d := fun n ↦ signBoundary T (b n)
  let Y := {x | ∀ g : G, ∃ r : ℝ, ∀ᶠ n in atTop, d n g x = r}
  have hd (g : G) (n : ℕ) : Measurable (d n g) := signBoundary_measurable (hb n) g
  have hY : Y ∈ ae T.measure := by
    apply ae_all_iff.mpr
    intro g
    let D := fun n : ℕ ↦ {x | d (n+1) g x ≠ d n g x}
    have hsum : (∑' n, T.measure (D n)) ≠ ∞ := by
      have h : (∑' n, ENNReal.ofReal (T.measure.real (D n))) ≠ ∞ :=
        (hch g).tsum_ofReal_ne_top
      simpa [Measure.real] using h
    filter_upwards [ae_eventually_notMem hsum] with x hx
    obtain ⟨n,hn⟩ := eventually_atTop.mp hx
    refine ⟨d n g x,eventually_atTop.mpr ⟨n,?_⟩⟩
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (not_not.mp (hn m hm)).trans ih
  have hYm : MeasurableSet Y := by
    have he : Y = ⋂ g : G, ({x | ∀ᶠ n in atTop, d n g x = 1} ∪
        {x | ∀ᶠ n in atTop, d n g x = -1}) := by
      ext x
      rw [mem_iInter]
      constructor
      · intro hx g
        obtain ⟨r,hr⟩ := hx g
        obtain ⟨n,hn⟩ := hr.exists
        have h : |r| = 1 := by rw [← hn]; exact signBoundary_abs (hu n) _ _
        rcases sign_alternative h with rfl|rfl
        · exact Or.inl hr
        · exact Or.inr hr
      · intro hx g
        rcases hx g with h|h
        · exact ⟨1,h⟩
        · exact ⟨-1,h⟩
    rw [he]
    exact MeasurableSet.iInter fun g ↦
      (measurable_eventual_eq (hd g) _).union (measurable_eventual_eq (hd g) _)
  have hinv (h : G) (x : X) (hx : x ∈ Y) : T.act h x ∈ Y := by
    intro g
    obtain ⟨r,hr⟩ := hx (g*h)
    obtain ⟨s,hs⟩ := hx h
    refine ⟨r * s, ?_⟩
    filter_upwards [hr,hs] with n hn hn'
    rw [← hn,← hn',show d n (g*h) x = d n g (T.act h x) * d n h x from
      signBoundary_cocycle (hu n) _ _ _,mul_assoc,
      sign_square (show |d n h x| = 1 from signBoundary_abs (hu n) _ _),mul_one]
  let c := fun g x ↦ if x ∈ Y ∧ (∀ᶠ n in atTop, d n g x = -1) then (-1 : ℝ) else 1
  have he (x : X) (hx : x ∈ Y) (g : G) : ∀ᶠ n in atTop, d n g x = c g x := by
    obtain ⟨r,hr⟩ := hx g
    obtain ⟨n,hn⟩ := hr.exists
    have h : |r| = 1 := by rw [← hn]; exact signBoundary_abs (hu n) _ _
    unfold c
    split
    · rename_i h
      exact h.2
    · rename_i h'
      rcases sign_alternative h with rfl|rfl
      · exact hr
      · exact (h' ⟨hx,hr⟩).elim
  have hm (g : G) : Measurable (c g) :=
    measurable_const.ite (hYm.inter (measurable_eventual_eq (hd g) (-1))) measurable_const
  have ha (g : G) (x : X) : |c g x| = 1 := by unfold c; split <;> norm_num
  have hc (g h : G) (x : X) : c (g*h) x = c g (T.act h x) * c h x := by
    by_cases hx : x ∈ Y
    · obtain ⟨n,h₁,h₂,h₃⟩ := ((he x hx (g*h)).and
        ((he _ (hinv h x hx) g).and (he x hx h))).exists
      rw [← h₁,← h₂,← h₃]
      exact signBoundary_cocycle (hu n) _ _ _
    · have hx' : T.act h x ∉ Y := by
        intro h'
        apply hx
        have hh := hinv h⁻¹ _ h'
        change (T.act h⁻¹ ∘ T.act h) x ∈ Y at hh
        rwa [← T.act_mul, inv_mul_cancel,T.act_one,id_eq] at hh
      simp [c,hx,hx']
  exact ⟨⟨c,hm,ha,hc⟩,Eventually.mono hY he⟩

end LightMixing
end
end

/-! ## LightMixing.DegreeStages -/

/-! # An iterative choice of sign coboundaries

The previously selected times are included in each successive finite
translation test. This replaces the Baire argument by summable changes.
-/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
    {q : Measure (X × X)} {t : ℕ → G}

structure SignStage (G X : Type*) [MeasurableSpace X] where
  sign : X → ℝ
  measurable : Measurable sign
  unit : ∀ x, |sign x| = 1
  index : ℕ
  past : Finset G

def stageError (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem stageError_pos (n : ℕ) : 0 < stageError n := by unfold stageError; positivity

theorem stageError_summable : Summable stageError :=
  summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

def SignStep (T : Mixing.System G X) (q : Measure (X × X)) (t : ℕ → G)
    (E : ℕ → Finset G) (A B : ℕ → Set X) (n : ℕ) (u v : SignStage G X) : Prop :=
  u.index < v.index ∧ u.past ⊆ v.past ∧ t v.index ∈ v.past ∧
  (∀ g ∈ u.past ∪ E n, T.measure.real {x |
    signBoundary T v.sign g x ≠ signBoundary T u.sign g x} ≤ stageError n) ∧
  (∀ i ≤ n, |signedRectangle T (t v.index) v.sign (A i) (B i) -
    diagonalRectangle q (A i) (B i)| < stageError n)

variable [Countable G] [Infinite G] [StandardBorelSpace X] [IsFiniteMeasure q]

theorem exists_sign_stages
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (hlim : GraphRectangleLimit T t q)
    (ht : ∀ (m : ℤ) (g : G), g ≠ 1 → ∀ᶠ k in atTop, t k ^ m ≠ g)
    (E : ℕ → Finset G) (A B : ℕ → Set X) (hA : ∀ j, MeasurableSet (A j))
    (hB : ∀ j, MeasurableSet (B j)) :
    ∃ u : ℕ → SignStage G X, ∀ n, SignStep T q t E A B n (u n) (u (n+1)) := by
  obtain ⟨k,σ,hk,hm,hs,hshift,hrect⟩ := lemma4_3_rectangles hfree hlim ht
  have step (n : ℕ) (u : SignStage G X) : ∃ v, SignStep T q t E A B n u v := by
    have hkt : ∀ᶠ j in atTop, u.index < k j :=
      hk.tendsto_atTop.eventually (eventually_gt_atTop _)
    have hsmall := eventually_all.mpr fun g : (u.past ∪ E n : Finset G) ↦
      (hshift g).eventually_lt_const (stageError_pos n)
    have htests := eventually_all.mpr fun i : Fin (n+1) ↦ Metric.tendsto_nhds.mp
      (tendsto_signedRectangle_correction hm hs hrect u.measurable u.unit (hA i) (hB i))
      _ (stageError_pos n)
    obtain ⟨j,hj,hshift',hrect'⟩ := (hkt.and (hsmall.and htests)).exists
    refine ⟨⟨u.sign * σ j,u.measurable.mul (hm j),
      fun x ↦ by simp [abs_mul,u.unit,hs],k j,insert (t (k j)) u.past⟩,
      hj, Finset.subset_insert _ _, Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro g hg
      exact (signBoundary_change (T := T) (b := u.sign) (hm j) (hs j) g).trans
        (hshift' ⟨g,hg⟩).le
    · intro i hi
      simpa only [Real.dist_eq] using hrect' ⟨i,by omega⟩
  choose nextStep hn using step
  let start : SignStage G X := ⟨fun _ ↦ 1,measurable_const,fun _ ↦ abs_one,0,∅⟩
  let u : ℕ → SignStage G X := Nat.rec start (fun n w ↦ nextStep n w)
  exact ⟨u,fun n ↦ hn n (u n)⟩

omit [Countable G] [Infinite G] [StandardBorelSpace X] [IsFiniteMeasure q] in
theorem stage_changes_summable {E : ℕ → Finset G} {A B : ℕ → Set X}
    {u : ℕ → SignStage G X} (hu : ∀ n, SignStep T q t E A B n (u n) (u (n+1)))
    (hE : ∀ g, ∀ᶠ n in atTop, g ∈ E n) (g : G) :
    Summable (fun n ↦ T.measure.real {x |
      signBoundary T (u (n+1)).sign g x ≠ signBoundary T (u n).sign g x}) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hE g)
  rw [← summable_nat_add_iff N]
  apply Summable.of_nonneg_of_le (fun n ↦ measureReal_nonneg) _
    ((summable_nat_add_iff N).mpr stageError_summable)
  intro n
  exact (hu (n+N)).2.2.2.1 g (Finset.mem_union_right _ (hN _ (by omega)))

end LightMixing
end
end

/-! ## LightMixing.DegreeCocycleLimit -/

/-! # Controlling the previous times in the limiting cocycle -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
    {q : Measure (X × X)} {t : ℕ → G}

/-- A change on a set of mass δ perturbs any sign coefficient by at most 2δ. -/
theorem sign_setIntegral_diff {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hu : ∀ x, |f x| = 1) (hv : ∀ x, |g x| = 1) (A : Set X) :
    |(∫ x in A, f x ∂μ) - ∫ x in A, g x ∂μ| ≤ 2 * μ.real {x | f x ≠ g x} := by
  have hfi : Integrable f μ := bounded_sign_integrable hf fun x ↦ (hu x).le
  have hgi : Integrable g μ := bounded_sign_integrable hg fun x ↦ (hv x).le
  let S := {x | f x ≠ g x}
  have hm : MeasurableSet S := (measurableSet_eq_fun hf hg).compl
  have hi : Integrable (S.indicator (fun _ ↦ (2 : ℝ))) μ := (integrable_const _).indicator hm
  rw [← integral_sub hfi.integrableOn hgi.integrableOn, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle (x : X) : ‖f x - g x‖ ≤ S.indicator (fun _ ↦ (2 : ℝ)) x := by
    by_cases he : f x = g x
    · simp [S,he]
    · rw [indicator_of_mem (show x ∈ S from he), Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by rw [hu,hv];norm_num)
  have hnorm : Integrable (fun x ↦ ‖f x - g x‖) μ := (hfi.sub hgi).norm
  refine (integral_mono hnorm.integrableOn hi.integrableOn hle).trans ?_
  rw [setIntegral_indicator hm, setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) (by norm_num)

theorem sign_stage_limit_bound {E : ℕ → Finset G} {A B : ℕ → Set X}
    {u : ℕ → SignStage G X} (hu : ∀ n, SignStep T q t E A B n (u n) (u (n+1)))
    (c : SignCocycle T) (hc : ∀ᵐ x ∂T.measure, ∀ g : G,
      ∀ᶠ n in atTop, signBoundary T (u n).sign g x = c.val g x)
    {n : ℕ} {g : G} (hg : g ∈ (u n).past) (C : Set X) :
    |(∫ x in C, c.val g x ∂T.measure) -
      ∫ x in C, signBoundary T (u n).sign g x ∂T.measure| ≤ 4 * stageError n := by
  let f := fun m ↦ signBoundary T (u m).sign g
  let I := fun m ↦ ∫ x in C, f m x ∂T.measure
  have hpast (m : ℕ) (hm : n ≤ m) : g ∈ (u m).past := by
    induction m,hm using Nat.le_induction with
    | base => exact hg
    | succ m hm ih => exact (hu m).2.1 ih
  have hstep (m : ℕ) (hm : n ≤ m) : |I (m+1) - I m| ≤ 2 * stageError m := by
    have hh := (hu m).2.2.2.1 g (Finset.mem_union_left _ (hpast m hm))
    apply (sign_setIntegral_diff (signBoundary_measurable (u (m+1)).measurable g)
      (signBoundary_measurable (u m).measurable g)
      (signBoundary_abs (u (m+1)).unit g) (signBoundary_abs (u m).unit g) C).trans
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have htail (m : ℕ) (hm : n ≤ m) :
      |I m - I n| ≤ 4 * stageError n - 4 * stageError m := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have he : stageError (m+1) = stageError m / 2 := by
        unfold stageError
        rw [pow_succ]
        ring
      refine (abs_sub_le _ (I m) _).trans ?_
      linarith [hstep m hm]
  have hl : Tendsto I atTop (𝓝 (∫ x in C, c.val g x ∂T.measure)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (signBoundary_measurable (u m).measurable g).aestronglyMeasurable)
      (integrable_const _)
    · exact fun m ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (signBoundary_abs (T := T) (u m).unit g x).le
    · filter_upwards [hc.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
      exact tendsto_const_nhds.congr' (EventuallyEq.symm (hx g))
  apply le_of_tendsto ((hl.sub (tendsto_const_nhds (x := I n))).abs)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (htail m hm).trans (sub_le_self _ (by have := stageError_pos m; positivity))

/-- The selected multiplying signs are replaced by one exact cocycle.
All measurable rectangle tests share the same choice of times. -/
theorem exists_diagonal_cocycle [Countable G] [Infinite G] [StandardBorelSpace X]
    [IsFiniteMeasure q]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (hlim : GraphRectangleLimit T t q)
    (ht : ∀ (m : ℤ) (g : G), g ≠ 1 → ∀ᶠ k in atTop, t k ^ m ≠ g) :
    ∃ (c : SignCocycle T) (k : ℕ → ℕ), StrictMono k ∧
      ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
        Tendsto (fun n ↦ ∫ x in A ∩ T.act (t (k n)) ⁻¹' B, c.val (t (k n)) x ∂T.measure)
          atTop (𝓝 (diagonalRectangle q A B)) := by
  obtain ⟨𝒜,hcount,hd⟩ := exists_countable_measureDense T.measure
  let _ := hcount.to_subtype
  let _ : Nonempty 𝒜 := hd.nonempty.to_subtype
  obtain ⟨a,ha⟩ := exists_surjective_nat G
  obtain ⟨r,hr⟩ := exists_surjective_nat (𝒜 × 𝒜)
  let A := fun n ↦ (r n).1.val
  let B := fun n ↦ (r n).2.val
  let E := fun n ↦ (Finset.range (n+1)).image a
  have hE (g : G) : ∀ᶠ n in atTop, g ∈ E n := by
    obtain ⟨i,rfl⟩ := ha g
    filter_upwards [eventually_ge_atTop i] with n hn
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  obtain ⟨u,hu⟩ := exists_sign_stages hfree hlim ht E A B
    (fun n ↦ hd.measurable _ (r n).1.property) (fun n ↦ hd.measurable _ (r n).2.property)
  obtain ⟨c,hc⟩ := cocycle_of_summable_changes
    (fun n ↦ (u n).measurable) (fun n ↦ (u n).unit) (stage_changes_summable hu hE)
  let k := fun n ↦ (u (n+1)).index
  let σ := fun n ↦ (u (n+1)).sign
  have herr := stageError_summable.tendsto_atTop_zero
  have h (C D : 𝒜) : Tendsto (fun n ↦ signedRectangle T (t (k n)) (σ n) C D)
      atTop (𝓝 (diagonalRectangle q C D)) := by
    obtain ⟨i,hi⟩ := hr (C,D)
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [eventually_ge_atTop i, herr.eventually_lt_const he] with n hn hε
    rw [Real.dist_eq]
    simpa only [A,B,hi,k,σ] using ((hu n).2.2.2.2 i hn).trans hε
  refine ⟨c,k,strictMono_nat_of_lt_succ (fun n ↦ (hu (n+1)).1),?_⟩
  intro P Q hP hQ
  have hl := signedRectangle_of_dense (a := fun n ↦ t (k n)) (σ := σ) hlim hd
    (fun n ↦ (u (n+1)).measurable) (fun n ↦ (u (n+1)).unit) h hP hQ
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hl (ε / 2) (by positivity),
    herr.eventually_lt_const (by positivity : 0 < ε / 8)] with n hn hε
  refine (dist_triangle _ (signedRectangle T (t (k n)) (σ n) P Q) _).trans_lt ?_
  have hbound := sign_stage_limit_bound hu c hc (hu n).2.2.1 (P ∩ T.act (t (k n)) ⁻¹' Q)
  have hhalf : stageError (n+1) = stageError n / 2 := by
    unfold stageError
    rw [pow_succ]
    ring
  rw [Real.dist_eq]
  exact (add_lt_add_of_le_of_lt hbound hn).trans_le (by linarith)

end LightMixing
end
end

/-! ## LightMixing.DegreeDouble -/

/-! # The probability measure on a pair of sheets -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology ENNReal Classical

namespace LightMixing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Equip the two sheets with equal weights over the given base. -/
def sheetMeasure (μ : Measure X) : Measure (X × Bool) :=
  (2 : ℝ≥0∞)⁻¹ • (μ.map (fun x ↦ (x,false)) + μ.map (fun x ↦ (x,true)))

omit [IsProbabilityMeasure μ] in
theorem sheetMeasure_apply {C : Set (X × Bool)} (hC : MeasurableSet C) :
    sheetMeasure μ C = (2 : ℝ≥0∞)⁻¹ *
      (μ ((fun x ↦ (x,false)) ⁻¹' C) + μ ((fun x ↦ (x,true)) ⁻¹' C)) := by
  rw [sheetMeasure,Measure.smul_apply,smul_eq_mul,Measure.add_apply,
    Measure.map_apply measurable_prodMk_right hC,Measure.map_apply measurable_prodMk_right hC]

instance sheetMeasure_probability : IsProbabilityMeasure (sheetMeasure μ) := by
  constructor
  rw [sheetMeasure_apply MeasurableSet.univ,preimage_univ,preimage_univ,
    measure_univ,one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem sheetMeasure_real {C : Set (X × Bool)} (hC : MeasurableSet C) :
    (sheetMeasure μ).real C = (μ.real ((fun x ↦ (x,false)) ⁻¹' C) +
      μ.real ((fun x ↦ (x,true)) ⁻¹' C)) / 2 := by
  rw [measureReal_def,sheetMeasure_apply hC,ENNReal.toReal_mul,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [measureReal_def,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  ring

/-- Indicator form of the average over both sheets. -/
theorem sheetMeasure_indicator {C : Set (X × Bool)} (hC : MeasurableSet C) :
    (sheetMeasure μ).real C = (∫ x, C.indicator (fun _ ↦ (1 : ℝ)) (x,false) +
      C.indicator (fun _ ↦ (1 : ℝ)) (x,true) ∂μ) / 2 := by
  have hp (v : Bool) (x : X) : C.indicator (fun _ ↦ (1 : ℝ)) (x,v) =
      ((fun y ↦ (y,v)) ⁻¹' C).indicator (1 : X → ℝ) x := by
    by_cases hx : (x,v) ∈ C <;> simp [hx]
  have hi (v : Bool) : Integrable (((fun y ↦ (y,v)) ⁻¹' C).indicator (1 : X → ℝ)) μ :=
    (integrable_const _).indicator (measurable_prodMk_right hC)
  simp_rw [hp]
  rw [integral_add (hi false) (hi true), integral_indicator_one (measurable_prodMk_right hC),
    integral_indicator_one (measurable_prodMk_right hC),sheetMeasure_real hC]

omit [IsProbabilityMeasure μ] in
theorem sheetMeasure_fst : MeasurePreserving Prod.fst (sheetMeasure μ) μ := by
  refine ⟨measurable_fst,?_⟩
  ext A hA
  rw [Measure.map_apply measurable_fst hA,sheetMeasure_apply (measurable_fst hA)]
  change (2 : ℝ≥0∞)⁻¹ * (μ A + μ A) = μ A
  rw [← two_mul,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]

theorem sheetMeasure_rect (v : Bool) {A : Set X} (hA : MeasurableSet A) :
    (sheetMeasure μ).real (A ×ˢ {v}) = μ.real A / 2 := by
  rw [sheetMeasure_real (hA.prod (measurableSet_singleton _))]
  cases v <;> simp [Set.preimage]

variable {G : Type*} [CommGroup G] {T : Mixing.System G X}

namespace SignCocycle

def act (c : SignCocycle T) (g : G) (z : X × Bool) : X × Bool :=
  (T.act g z.1, if c.val g z.1 = 1 then z.2 else !z.2)

theorem act_measurable (c : SignCocycle T) (g : G) : Measurable (c.act g) :=
  ((T.preserves g).measurable.comp measurable_fst).prodMk
    (measurable_snd.ite ((c.measurable g).comp measurable_fst (measurableSet_singleton _))
      ((measurable_of_countable (fun v : Bool ↦ !v)).comp measurable_snd))

theorem act_preserves (c : SignCocycle T) (g : G) :
    MeasurePreserving (c.act g) (sheetMeasure T.measure) (sheetMeasure T.measure) := by
  refine ⟨c.act_measurable g,?_⟩
  ext C hC
  rw [Measure.map_apply (c.act_measurable g) hC]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def, ← measureReal_def,
    sheetMeasure_indicator ((c.act_measurable g) hC),sheetMeasure_real hC]
  let P := fun v : Bool ↦ T.act g ⁻¹' ((fun x ↦ (x,v)) ⁻¹' C)
  have hp (v : Bool) : MeasurableSet (P v) :=
    (T.preserves g).measurable (measurable_prodMk_right hC)
  have hi (v : Bool) : Integrable ((P v).indicator (1 : X → ℝ)) T.measure :=
    (integrable_const _).indicator (hp v)
  have he (x : X) :
      (c.act g ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) (x,false) +
      (c.act g ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) (x,true) =
        (P false).indicator 1 x + (P true).indicator 1 x := by
    by_cases h : c.val g x = 1
    · simp [P,Set.indicator,act,h]
    · simp [P,Set.indicator,act,h,add_comm]
  simp_rw [he]
  rw [integral_add (hi false) (hi true),integral_indicator_one (hp false),
    integral_indicator_one (hp true)]
  unfold P
  rw [(T.preserves g).measureReal_preimage (measurable_prodMk_right hC).nullMeasurableSet,
    (T.preserves g).measureReal_preimage (measurable_prodMk_right hC).nullMeasurableSet]

def system (c : SignCocycle T) : Mixing.System G (X × Bool) where
  measure := sheetMeasure T.measure
  probability := inferInstance
  act := c.act
  preserves := c.act_preserves
  act_one := by
    funext z
    have h := c.cocycle 1 1 z.1
    rw [one_mul,T.act_one,id_eq,sign_square (c.abs_eq _ _)] at h
    simp [act,h,T.act_one]
  act_mul := by
    intro g h
    funext z
    rcases sign_alternative (c.abs_eq h z.1) with e|e <;>
      rcases sign_alternative (c.abs_eq g (T.act h z.1)) with e'|e' <;>
      norm_num [act,T.act_mul,c.cocycle,e,e']

def projection (c : SignCocycle T) : FactorMap c.system T where
  toFun := Prod.fst
  preserves := sheetMeasure_fst
  equivariant := fun _ ↦ rfl

end SignCocycle

end LightMixing
end
end

/-! ## LightMixing.DegreeDoubleLimit -/

/-! # Computing the limiting transitions between the two sheets -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
    {q : Measure (X × X)} {t : ℕ → G}

namespace SignCocycle

/-- For a base rectangle, projecting onto the two signs gives the
half-sum and half-difference of the ordinary and twisted coefficients. -/
theorem sheet_correlation (c : SignCocycle T) (g : G)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (v w : Bool) :
    c.system.measure.real ((A ×ˢ {v}) ∩ c.system.act g ⁻¹' (B ×ˢ {w})) =
      (T.measure.real (A ∩ T.act g ⁻¹' B) + (if v = w then 1 else -1 : ℝ) *
        ∫ x in A ∩ T.act g ⁻¹' B, c.val g x ∂T.measure) / 4 := by
  let D := A ∩ T.act g ⁻¹' B
  let C := (A ×ˢ {v}) ∩ c.act g ⁻¹' (B ×ˢ {w})
  have hD : MeasurableSet D := hA.inter ((T.preserves g).measurable hB)
  have hC : MeasurableSet C := (hA.prod (measurableSet_singleton v)).inter
    (c.act_measurable g (hB.prod (measurableSet_singleton w)))
  let e : ℝ := if v = w then 1 else -1
  have hi : Integrable (c.val g) T.measure :=
    bounded_sign_integrable (c.measurable g) (fun x ↦ (c.abs_eq g x).le)
  have hfi : Integrable (D.indicator (1 : X → ℝ)) T.measure := (integrable_const _).indicator hD
  have he (x : X) : C.indicator (fun _ ↦ (1 : ℝ)) (x,false) +
      C.indicator (fun _ ↦ (1 : ℝ)) (x,true) =
      (D.indicator 1 x + e * D.indicator (c.val g) x) / 2 := by
    by_cases hx : x ∈ A
    · by_cases hy : T.act g x ∈ B
      · rcases sign_alternative (c.abs_eq g x) with hc|hc <;> cases v <;> cases w <;>
          norm_num [C,D,e,Set.indicator,act,hx,hy,hc]
      · simp [C,D,Set.indicator,act,hy]
    · simp [C,D,Set.indicator,act,hx]
  change (sheetMeasure T.measure).real C = (T.measure.real D + e * ∫ x in D, c.val g x ∂T.measure) / 4
  rw [sheetMeasure_indicator hC]
  simp_rw [he]
  rw [integral_div,integral_add hfi ((hi.indicator hD).const_mul e),
    integral_const_mul,integral_indicator_one hD, integral_indicator hD]
  ring

/-- Rectangle coefficients for the limiting sheet kernel. -/
def SheetLimit (c : SignCocycle T) (p : Ultrafilter G) (q : Measure (X × X)) : Prop :=
  ∀ (A B : Set X) (v w : Bool), MeasurableSet A → ∀ hB : MeasurableSet B,
    (∫ z in A ×ˢ {v}, c.system.eventLimit p
      (hB.prod (measurableSet_singleton w)) z ∂c.system.measure) =
      (q.real (A ×ˢ B) + (if v = w then 1 else -1 : ℝ) * diagonalRectangle q A B) / 4

/-- The two-sheet limit is achieved by an escaping ultrafilter on the
same group, with both coefficients computed on a common subsequence. -/
theorem exists_sheet_limit [Countable G] [Infinite G] [StandardBorelSpace X]
    [IsFiniteMeasure q]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (hlim : GraphRectangleLimit T t q) (hesc : Tendsto t atTop cofinite)
    (ht : ∀ (m : ℤ) (g : G), g ≠ 1 → ∀ᶠ k in atTop, t k ^ m ≠ g) :
    ∃ (c : SignCocycle T) (p : Ultrafilter G), p ∈ freeUltrafilters G ∧ c.SheetLimit p q := by
  obtain ⟨c,k,hk,hc⟩ := exists_diagonal_cocycle hfree hlim ht
  obtain ⟨p,hp⟩ := exists_ultrafilter_le (Filter.map (t ∘ k) atTop)
  refine ⟨c,p,hp.trans (hesc.comp hk.tendsto_atTop),?_⟩
  intro A B v w hA hB
  refine tendsto_nhds_unique (c.system.tendsto_eventLimit p
    (hA.prod (measurableSet_singleton v)) (hB.prod (measurableSet_singleton w))) ?_
  apply Tendsto.mono_left _ hp
  apply Filter.tendsto_map'_iff.mpr
  simp only [Function.comp_def,c.sheet_correlation _ hA hB]
  exact (((hlim _ _ hA hB).comp hk.tendsto_atTop).add
    ((hc _ _ hA hB).const_mul (if v = w then (1 : ℝ) else -1))).div_const 4

end SignCocycle

end LightMixing
end

/-! ## LightMixing.DegreeRecovery -/

/-! # Recovering single-sheet events from two limiting supports -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
    {q : Measure (X × X)} [IsFiniteMeasure q] {p : Ultrafilter G}

theorem null_of_no_positive_strip {μ : Measure X} [IsProbabilityMeasure μ]
    {C : Set (X × Bool)} (hC : MeasurableSet C)
    (h : ∀ (A : Set X) (v : Bool), MeasurableSet A → 0 < μ.real A → A ×ˢ {v} ⊆ C → False) :
    sheetMeasure μ C = 0 := by
  have hz (v : Bool) : μ.real ((fun x ↦ (x,v)) ⁻¹' C) = 0 := by
    apply le_antisymm _ measureReal_nonneg
    apply le_of_not_gt
    intro ha
    refine h _ v (measurable_prodMk_right hC) ha ?_
    rintro ⟨x,b⟩ ⟨hx,hb⟩
    change b = v at hb
    subst b
    exact hx
  rw [← measureReal_eq_zero_iff, sheetMeasure_real hC,hz,hz,add_zero,zero_div]

namespace SignCocycle

variable {c : SignCocycle T}

private theorem positive_strip_nonzero {B : Set X} (hB : MeasurableSet B)
    {A : Set X} (hA : MeasurableSet A) {v w : Bool}
    (hp : 0 < T.measure.real A)
    (hsub : A ×ˢ {v} ⊆ {z | 0 < c.system.eventLimit p
      (hB.prod (measurableSet_singleton w)) z}) :
    (∫ z in A ×ˢ {v}, c.system.eventLimit p
      (hB.prod (measurableSet_singleton w)) z ∂c.system.measure) ≠ 0 := by
  intro he
  have hmiss := (c.system.zero_iff_misses p (hA.prod (measurableSet_singleton v))
    (hB.prod (measurableSet_singleton w))).mp he
  have hz : c.system.measure (A ×ˢ {v}) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hmiss] with z hz hx
    exact hz hx (hsub hx)
  have he' := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hz
  change (sheetMeasure T.measure).real (A ×ˢ {v}) = 0 at he'
  rw [sheetMeasure_rect _ hA] at he'
  exact (div_pos hp (by norm_num : (0 : ℝ) < 2)).ne' he'

/-- On a base cell whose internal transitions are all diagonal, the
difference of the two sheet supports recovers precisely the chosen sheet. -/
theorem SheetLimit.pure_strip (hl : c.SheetLimit p q) (hp : p ∈ freeUltrafilters G)
    (hdiag : ∀ A : Set X, MeasurableSet A → 0 < T.measure.real A →
      0 < diagonalRectangle q A A)
    {B : Set X} (hB : MeasurableSet B)
    (hpure : q.real (B ×ˢ B) = diagonalRectangle q B B) (v : Bool) :
    MeasurableSet[c.system.supportSigma (freeUltrafilters G)] (B ×ˢ {v}) := by
  let H := fun w : Bool ↦ {z | 0 < c.system.eventLimit p
    (hB.prod (measurableSet_singleton w)) z}
  have hH (w : Bool) : MeasurableSet[c.system.supportSigma (freeUltrafilters G)] (H w) :=
    c.system.supportSigma_measurableSet_pos _ hp _
  have hm (w : Bool) : MeasurableSet (H w) := c.system.supportSigma_le _ _ (hH w)
  have hv : v ≠ !v := by cases v <;> decide
  have hm' := hB.prod (measurableSet_singleton v)
  apply c.system.supportSigma_measurableSet_of_ae_eq _ hm' ((hH v).diff (hH (!v)))
  have hneg : B ×ˢ {v} ≤ᵐ[c.system.measure] (H (!v))ᶜ := by
    apply (c.system.zero_iff_misses p hm' (hB.prod (measurableSet_singleton (!v)))).mp
    rw [hl B B v (!v) hB hB,ite_eq_right hv,hpure]
    ring
  have hpos : B ×ˢ {v} ≤ᵐ[c.system.measure] H v := by
    apply ae_le_set.mpr
    apply null_of_no_positive_strip (hm'.diff (hm v))
    intro A w hA hAp hsub
    have hn : A.Nonempty := by
      by_contra h
      simp [Set.not_nonempty_iff_eq_empty.mp h] at hAp
    obtain ⟨x,hx⟩ := hn
    have he : w = v := (hsub (show (x,w) ∈ A ×ˢ {w} from ⟨hx,rfl⟩)).1.2
    subst w
    have hAB : A ⊆ B := fun y hy ↦
      (hsub (show (y,v) ∈ A ×ˢ {v} from ⟨hy,rfl⟩)).1.1
    have hle : A ×ˢ {v} ≤ᵐ[c.system.measure] (H v)ᶜ :=
      Eventually.of_forall fun _ hz ↦ (hsub hz).2
    have hz := (c.system.zero_iff_misses p (hA.prod (measurableSet_singleton v)) hm').mpr hle
    rw [hl A B v v hA hB,ite_eq_left rfl,one_mul] at hz
    have hd : 0 < diagonalRectangle q A B := (hdiag A hA hAp).trans_le
      (measureReal_mono (fun _ h ↦ ⟨⟨h.1.1,hAB h.1.2⟩,h.2⟩))
    linarith [show 0 ≤ q.real (A ×ˢ B) from measureReal_nonneg]
  have hrev : H v \ H (!v) ≤ᵐ[c.system.measure] B ×ˢ {v} := by
    apply ae_le_set.mpr
    apply null_of_no_positive_strip (((hm v).diff (hm (!v))).diff hm')
    intro A w hA hAp hsub
    have hne := positive_strip_nonzero (c := c) (p := p) (w := v) (v := w)
      hB hA hAp (fun _ hz ↦ (hsub hz).1.1)
    have hle : A ×ˢ {w} ≤ᵐ[c.system.measure] (H (!v))ᶜ :=
      Eventually.of_forall fun _ hz ↦ (hsub hz).1.2
    have hz := (c.system.zero_iff_misses p (hA.prod (measurableSet_singleton w))
      (hB.prod (measurableSet_singleton (!v)))).mpr hle
    rw [hl A B w (!v) hA hB] at hz
    rw [hl A B w v hA hB] at hne
    by_cases he : w = v
    · subst w
      have hd : diagonalRectangle q A B = 0 := by
        have heq : (A ×ˢ B) ∩ {z | z.1 = z.2} = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hxy⟩
          change x = y at hxy
          subst y
          exact (hsub (show (x,v) ∈ A ×ˢ {v} from ⟨hx,rfl⟩)).2 ⟨hy,rfl⟩
        rw [diagonalRectangle,heq,measureReal_empty]
      simp only [hd,mul_zero] at hz hne
      exact hne hz
    · have he' : w = !v := by cases w <;> cases v <;> simp at he ⊢
      rw [ite_eq_right he] at hne
      rw [ite_eq_left he'] at hz
      apply hne
      linarith [show 0 ≤ q.real (A ×ˢ B) from measureReal_nonneg,
        show 0 ≤ diagonalRectangle q A B from measureReal_nonneg]
  rw [eventuallyEqSet_iff]
  filter_upwards [hpos,hneg,hrev] with z ha hb hc
  exact ⟨fun h ↦ ⟨ha h,hb h⟩,hc⟩

end SignCocycle

end LightMixing
end

/-! ## LightMixing.DegreeFree -/

/-! # A support-generated two-sheet extension for a free action -/

section

open MeasureTheory MeasurableSpace Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X ι : Type*} [CommGroup G] [MeasurableSpace X] [StandardBorelSpace X]
    [Fintype ι] {T : Mixing.System G X} {w : ι → ℝ} {S : ι → X ≃ᵐ X}

/-- Countably many cells cover any event. Inside each cell, two members
of the same finite row must agree. -/
theorem cover_by_pure_cells (S : ι → X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) :
    ∃ C : (ι × ι → ℕ × Bool) → Set X, A = ⋃ u, C u ∧ (∀ u, MeasurableSet (C u)) ∧
      ∀ u x i j, S i x ∈ C u → S j x ∈ C u → S i x = S j x := by
  obtain ⟨f,hf,hi⟩ := measurable_injection_nat_bool_of_countablySeparated X
  let R := fun ij : ι × ι ↦ (S ij.1).symm.trans (S ij.2)
  let B := fun (i : ι × ι) (v : ℕ × Bool) ↦
    {x | f x v.1 = v.2} ∩ ({x | R i x = x} ∪ {x | f (R i x) v.1 ≠ v.2})
  let C := fun u : ι × ι → ℕ × Bool ↦ A ∩ ⋂ i, B i (u i)
  refine ⟨C,?_,?_,?_⟩
  · ext x
    constructor
    · intro hx
      have h (i : ι × ι) : ∃ v, x ∈ B i v := by
        by_cases he : R i x = x
        · exact ⟨(0,f x 0),rfl,Or.inl he⟩
        obtain ⟨k,hk⟩ : ∃ k, f (R i x) k ≠ f x k := by
          by_contra! h'
          exact he (hi (funext h'))
        exact ⟨(k,f x k),rfl,Or.inr hk⟩
      choose u hu using h
      exact mem_iUnion.mpr ⟨u,hx,mem_iInter.mpr hu⟩
    · intro h
      obtain ⟨u,hu⟩ := mem_iUnion.mp h
      exact hu.1
  · intro u
    refine hA.inter (MeasurableSet.iInter fun i ↦ ?_)
    have hm := (measurable_pi_apply (u i).1).comp hf
    exact (hm (measurableSet_singleton _)).inter
      ((measurableSet_eq_fun (R i).measurable measurable_id).union
        ((hm.comp (R i).measurable) (measurableSet_singleton _)).compl)
  · intro u x i j hx hy
    have hh : R (i,j) (S i x) = S j x := by simp [R]
    have h₁ : S i x ∈ B (i,j) (u (i,j)) := mem_iInter.mp hx.2 _
    have h₂ : S j x ∈ B (i,j) (u (i,j)) := mem_iInter.mp hy.2 _
    rcases h₁.2 with h|h
    · exact (show R (i,j) (S i x) = S i x from h).symm.trans hh
    · apply (h _).elim
      rw [hh]
      exact h₂.1

theorem SignCocycle.SheetLimit.generated [Nonempty ι] {c : SignCocycle T} {p : Ultrafilter G}
    (hl : c.SheetLimit p (differenceGraph T.measure w S)) (hp : p ∈ freeUltrafilters G)
    (hw : ∀ i, 0 < w i) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure) :
    c.system.IsSupportGenerated (freeUltrafilters G) := by
  have hstrip (v : Bool) (A : Set X) (hA : MeasurableSet A) :
      MeasurableSet[c.system.supportSigma (freeUltrafilters G)] (A ×ˢ {v}) := by
    obtain ⟨C,he,hm,hpure⟩ := cover_by_pure_cells S hA
    rw [he,show (⋃ u, C u) ×ˢ {v} = ⋃ u, C u ×ˢ {v} by ext; simp [exists_and_right]]
    exact MeasurableSet.iUnion fun u ↦ hl.pure_strip hp
      (differenceGraph_positive_diag hw hS) (hm u)
      (differenceGraph_pure w S (hm u) (hpure u)) v
  apply le_antisymm (c.system.supportSigma_le _)
  intro D hD
  have he : D = ⋃ v : Bool, ((fun x ↦ (x,v)) ⁻¹' D) ×ˢ {v} := by
    ext z
    simp
  rw [he]
  exact MeasurableSet.iUnion fun v ↦ hstrip v _ (measurable_prodMk_right hD)

/-- Free-action case of Theorem 4.2. The extension action and projection
are explicit, and the two sheets have equal product weights over the base. -/
theorem free_two_sheet_extension [Countable G] [Infinite G] [Nonempty ι]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (hw : ∀ i, 0 < w i)
    (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : FiniteRectangleLimit T p w (fun i ↦ S i)) :
    ∃ (U : Mixing.System G (X × Bool)) (π : FactorMap U T), π.toFun = Prod.fst ∧
      U.measure = sheetMeasure T.measure ∧ U.IsSupportGenerated (freeUltrafilters G) := by
  obtain ⟨t,ht,ha,hg⟩ := hlim.graph_sequence hp hw hS
  obtain ⟨c,p',hp',hc⟩ := SignCocycle.exists_sheet_limit hfree hg ht ha
  exact ⟨c.system,c.projection,rfl,rfl,hc.generated hp' hw hS⟩

/-- The actual finite-sum Koopman equation suffices for the construction. -/
theorem free_two_sheet_extension_of_operator [Countable G] [Infinite G] [Nonempty ι]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (hw : ∀ i, 0 < w i)
    (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ f, ultrafilterOperator T.koopmanRep p f =
      ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f) :
    ∃ (U : Mixing.System G (X × Bool)) (π : FactorMap U T), π.toFun = Prod.fst ∧
      U.measure = sheetMeasure T.measure ∧ U.IsSupportGenerated (freeUltrafilters G) :=
  free_two_sheet_extension hfree hp hw hS
    (finiteRectangleLimit_of_operator T p w (fun i ↦ S i) hS hlim)

end LightMixing
end

/-! ## LightMixing.DegreeProduct -/

/-! # Extending a finite rectangle formula from product rectangles -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology

namespace LightMixing

variable {G X Y ι : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype ι] {T : Mixing.System G X} {U : Mixing.System G Y}

private theorem from_rectangles {μ : Measure (X × Y)} [IsFiniteMeasure μ]
    {f : X × Y → ℝ} (hf : Integrable f μ)
    (w : ι → ℝ) (C : ι → Set (X × Y)) (hC : ∀ i, MeasurableSet (C i))
    (h : ∀ A : Set X, ∀ B : Set Y, MeasurableSet A → MeasurableSet B →
      (∫ x in A ×ˢ B, f x ∂μ) = ∑ i, w i * μ.real ((A ×ˢ B) ∩ C i))
    (D : Set (X × Y)) (hD : MeasurableSet D) :
    (∫ x in D, f x ∂μ) = ∑ i, w i * μ.real (D ∩ C i) := by
  let g := fun (x : X × Y) ↦ ∑ i, w i * (C i).indicator (fun _ ↦ (1 : ℝ)) x
  have hi (i : ι) :
      Integrable (fun x ↦ w i * (C i).indicator (fun _ ↦ (1 : ℝ)) x) μ :=
    ((integrable_const _).indicator (hC i)).const_mul _
  have hg : Integrable g μ := integrable_finsetSum _ (fun i _ ↦ hi i)
  have he (E : Set (X × Y)) :
      (∫ x in E, g x ∂μ) = ∑ i, w i * μ.real (E ∩ C i) := by
    unfold g
    rw [integral_finsetSum _ (fun i _ ↦ (hi i).integrableOn)]
    simp only [integral_const_mul,setIntegral_indicator (hC _),setIntegral_const,smul_eq_mul,mul_one]
  have hu : (∫ x, f x ∂μ) = ∫ x, g x ∂μ := by
    simpa using (h univ univ MeasurableSet.univ MeasurableSet.univ).trans
      (he (univ ×ˢ univ)).symm
  rw [← he]
  induction D, hD using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic _ h' =>
    obtain ⟨A,hA,B,hB,rfl⟩ := h'
    exact (h A B hA hB).trans (he _).symm
  | compl d hm ih => rw [setIntegral_compl hm hf,setIntegral_compl hm hg,ih,hu]
  | iUnion d hd hm ih =>
    rw [integral_iUnion hm hd hf.integrableOn,integral_iUnion hm hd hg.integrableOn]
    exact tsum_congr ih

private theorem product_real_flip {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] (R : Z ≃ᵐ Z) (hR : MeasurePreserving R μ μ)
    {A B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real (A ∩ R ⁻¹' B) = μ.real (B ∩ R.symm ⁻¹' A) := by
  rw [← hR.measureReal_preimage (hB.inter (R.symm.measurable hA)).nullMeasurableSet,
    preimage_inter,← preimage_comp,show (R.symm ∘ R) = id from
      funext fun _ ↦ R.symm_apply_apply _,preimage_id,inter_comm]

/-- A finite combination on a product is determined by its tests on products of events. -/
theorem finiteRectangleLimit_of_products (W : Mixing.System G (X × Y))
    (p : Ultrafilter G) (w : ι → ℝ) (R : ι → (X × Y) ≃ᵐ (X × Y))
    (hR : ∀ i, MeasurePreserving (R i) W.measure W.measure)
    (hl : ∀ A B : Set X, ∀ C D : Set Y, MeasurableSet A → MeasurableSet B →
      MeasurableSet C → MeasurableSet D →
      Tendsto (fun g ↦ W.measure.real ((A ×ˢ C) ∩ W.act g ⁻¹' (B ×ˢ D))) (p : Filter G)
        (𝓝 (∑ i, w i * W.measure.real ((A ×ˢ C) ∩ R i ⁻¹' (B ×ˢ D))))) :
    FiniteRectangleLimit W p w (fun i ↦ R i) := by
  have h (B : Set X) (D : Set Y) (hB : MeasurableSet B) (hD : MeasurableSet D) :=
    from_rectangles (W.integrable_eventLimit p (hB.prod hD)) w
      (fun i ↦ R i ⁻¹' (B ×ˢ D)) (fun i ↦ (R i).measurable (hB.prod hD))
      (fun A C hA hC ↦ tendsto_nhds_unique
        (W.tendsto_eventLimit p (hA.prod hC) (hB.prod hD)) (hl A B C D hA hB hC hD))
  intro A B hA hB
  have he (U : Set X) (V : Set Y) (hU : MeasurableSet U) (hV : MeasurableSet V) :
      (∫ x in U ×ˢ V, W.eventLimit (inverseUltrafilter p) hA x ∂W.measure) =
        ∑ i, w i * W.measure.real ((U ×ˢ V) ∩ (R i).symm ⁻¹' A) := by
    rw [← W.setIntegral_eventLimit_flip p hA (hU.prod hV),h U V hU hV _ hA]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·)
      (product_real_flip (R i) (hR i) hA (hU.prod hV))
  have hh := from_rectangles (W.integrable_eventLimit (inverseUltrafilter p) hA) w
    (fun i ↦ (R i).symm ⁻¹' A) (fun i ↦ (R i).symm.measurable hA) he B hB
  have hlim := W.tendsto_eventLimit p hA hB
  rw [W.setIntegral_eventLimit_flip p hA hB,hh] at hlim
  simpa only [← product_real_flip _ (hR _) hA hB] using hlim

/-- The product of a finite-combination limit with a rotation limit is again
a finite combination. -/
theorem FiniteRectangleLimit.prod_rotation {p : Ultrafilter G} {w : ι → ℝ}
    {S : ι → X ≃ᵐ X} (h : FiniteRectangleLimit T p w (fun i ↦ S i))
    (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (R : Y ≃ᵐ Y) (hR : MeasurePreserving R U.measure U.measure)
    (hr : ∀ C D : Set Y, MeasurableSet C → MeasurableSet D →
      Tendsto (fun g ↦ U.measure.real (C ∩ U.act g ⁻¹' D)) (p : Filter G)
        (𝓝 (U.measure.real (C ∩ R ⁻¹' D)))) :
    FiniteRectangleLimit (T.prod U) p w (fun i ↦ (S i).prodCongr R) := by
  apply finiteRectangleLimit_of_products (T.prod U) p w (fun i ↦ (S i).prodCongr R)
    (fun i ↦ (hS i).prod hR)
  intro A B C D hA hB hC hD
  change Tendsto (fun g ↦ (T.measure.prod U.measure).real ((A ×ˢ C) ∩
    Prod.map (T.act g) (U.act g) ⁻¹' (B ×ˢ D))) (p : Filter G)
      (𝓝 (∑ i, w i * (T.measure.prod U.measure).real ((A ×ˢ C) ∩
        Prod.map (S i) R ⁻¹' (B ×ˢ D))))
  have he := (h _ _ hA hB).mul (hr _ _ hC hD)
  simp only [preimage_prod_map_prod,prod_inter_prod,measureReal_prod_prod]
  simpa only [Finset.sum_mul,mul_assoc] using he

end LightMixing
end

/-! ## LightMixing.DegreeEmbedding -/

/-! # A countable family of separating characters -/

section

open Filter Set

namespace LightMixing

variable {G : Type*} [CommGroup G]

private noncomputable def rationalCircleInReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ))
    (AddSubgroup.zmultiples (1 : ℝ)) (Rat.castHom ℝ).toAddMonoidHom (by
      intro x hx
      obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      apply AddSubgroup.mem_zmultiples_iff.mpr
      exact ⟨n,by simp⟩)

private theorem rationalCircleInReal_kernel (x : AddCircle (1 : ℚ))
    (h : rationalCircleInReal x = 0) : x = 0 := by
  induction x using QuotientAddGroup.induction_on
  rename_i x
  change ((x : ℝ) : AddCircle (1 : ℝ)) = 0 at h
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  apply (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr
  refine ⟨n,?_⟩
  simp only [zsmul_one] at hn ⊢
  exact_mod_cast hn

/-- A product of circles indexed by the original group suffices. In particular
it is a countable product for a countably infinite acting group. -/
theorem exists_separating_circle_embedding (G : Type*) [CommGroup G] :
    ∃ a : G →* (G → Circle), Function.Injective a := by
  have hχ (i : G) : ∃ χ : CharacterModule (Additive G), i ≠ 1 → χ (Additive.ofMul i) ≠ 0 := by
    by_cases hi : i = 1
    · exact ⟨0,fun h ↦ (h hi).elim⟩
    obtain ⟨χ,hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
      (show Additive.ofMul i ≠ 0 from hi)
    exact ⟨χ,fun _ ↦ hχ⟩
  choose χ h using hχ
  let a : G →* (G → Circle) :=
    { toFun := fun g i ↦ AddCircle.toCircle (rationalCircleInReal (χ i (Additive.ofMul g)))
      map_one' := by ext i; simp
      map_mul' := by
        intro g k
        funext i
        simp [AddCircle.toCircle_add] }
  refine ⟨a,(MonoidHom.ker_eq_bot_iff a).mp ?_⟩
  ext i
  rw [Subgroup.mem_bot]
  constructor
  · intro hi
    by_contra hne
    have he : AddCircle.toCircle (rationalCircleInReal (χ i (Additive.ofMul i))) = 1 :=
      congrFun (show a i = 1 from hi) i
    apply h i hne
    apply rationalCircleInReal_kernel
    apply AddCircle.injective_toCircle one_ne_zero
    rwa [AddCircle.toCircle_zero]
  · rintro rfl
    exact a.ker.one_mem

end LightMixing
end

/-! ## LightMixing.DegreeRotation -/

/-! # Compact rotations and limits of translated events -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology

namespace LightMixing

variable {G : Type*} [CommGroup G]

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]

/-- A rotation system on the auxiliary compact group. -/
def auxiliaryRotation (a : G →* K) (ν : Measure K)
    [IsProbabilityMeasure ν] [IsMulLeftInvariant ν] : Mixing.System G K where
  measure := ν
  probability := inferInstance
  act g x := a g * x
  act_one := by funext x; simp
  act_mul := by intro g k; funext x; simp [mul_assoc]
  preserves g := measurePreserving_mul_left ν (a g)

/-- The continuity argument of FMZ, CompactRotations, specialized to
measurable-rectangle tests. -/
theorem rotation_rectangle (a : G →* K) (ν : Measure K)
    [IsProbabilityMeasure ν] [IsMulLeftInvariant ν] [ν.InnerRegularCompactLTTop]
    (p : Ultrafilter G) (C D : Set K) (hC : MeasurableSet C) (hD : MeasurableSet D) :
    Tendsto (fun g ↦ ν.real (C ∩ (auxiliaryRotation a ν).act g ⁻¹' D)) (p : Filter G)
      (𝓝 (ν.real (C ∩ MeasurableEquiv.mulLeft (Ultrafilter.extend a p) ⁻¹' D))) := by
  let T := auxiliaryRotation a ν
  let t := Ultrafilter.extend a p
  let R := fun u : K ↦ (⟨fun x ↦ u * x, continuous_const.mul continuous_id⟩ : ContinuousMap K K)
  have hc : Continuous R :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous (fun z : K × K ↦ z.1 * z.2)
      exact continuous_fst.mul continuous_snd)
  have hrot := (hc.tendsto t).comp (tendsto_ultrafilterExtend a p)
  have hlim : Tendsto (fun g ↦ T.koopmanRep g (eventVector T hD)) (p : Filter G)
      (𝓝 (Lp.compMeasurePreserving (fun x ↦ t * x) (measurePreserving_mul_left ν t)
        (eventVector T hD))) :=
    tendsto_const_nhds.compMeasurePreservingLp hrot
      (fun g ↦ measurePreserving_mul_left ν (a g)) (measurePreserving_mul_left ν t) (by norm_num)
  have h := (Complex.continuous_re.tendsto _).comp
    (((InnerProductSpace.toDual ℂ _ (eventVector T hC)).continuous.tendsto _).comp hlim)
  simp only [Function.comp_def,InnerProductSpace.toDual_apply_apply,koopman_event_coeff,
    Complex.ofReal_re] at h
  have hpre : MeasurePreserving (fun x ↦ t * x) T.measure T.measure :=
    measurePreserving_mul_left ν t
  change Tendsto (fun g ↦ T.measure.real (C ∩ T.act g ⁻¹' D)) (p : Filter G)
    (𝓝 (inner ℂ (eventVector T hC)
      (Lp.compMeasurePreserving (fun x ↦ t * x) hpre (eventVector T hD))).re) at h
  rw [eventVector,eventVector,Lp.indicatorConstLp_compMeasurePreserving,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one] at h
  exact h

/-- The full compact group is a normalization set for its Haar probability. -/
def wholeCompact (K : Type*) [TopologicalSpace K] [CompactSpace K] [Nonempty K] :
    TopologicalSpace.PositiveCompacts K :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

instance wholeCompact_probability : IsProbabilityMeasure (haarMeasure (wholeCompact K)) :=
  ⟨haarMeasure_self (K₀ := wholeCompact K)⟩

end LightMixing
end
end

/-! ## LightMixing.DegreeCover -/

/-! # The factor inclusion of Theorem 4.2 -/

section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology

namespace LightMixing

variable {G X ι : Type*} [CommGroup G] [Countable G] [Infinite G]
    [MeasurableSpace X] [StandardBorelSpace X]
    [Fintype ι] [Nonempty ι] {T : Mixing.System G X} {w : ι → ℝ} {S : ι → X ≃ᵐ X}

/-- The class C inclusion in the factor formulation of Theorem 4.2.
We use the full product of circles with normalized Haar measure. The
translation action is free even if its image is not dense. -/
theorem classC_support_generated_cover {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (hw : ∀ i, 0 < w i) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hl : FiniteRectangleLimit T p w (fun i ↦ S i)) :
    letI : MeasurableSpace (G → Circle) := borel (G → Circle)
    ∃ U : Mixing.System G ((X × (G → Circle)) × Bool), Nonempty (FactorMap U T) ∧
      U.IsSupportGenerated (freeUltrafilters G) := by
  let _ : MeasurableSpace (G → Circle) := borel (G → Circle)
  let _ : BorelSpace (G → Circle) := ⟨rfl⟩
  obtain ⟨a,ha⟩ := exists_separating_circle_embedding G
  let ν := haarMeasure (wholeCompact (G → Circle))
  let R := auxiliaryRotation a ν
  let W := T.prod R
  let e := MeasurableEquiv.mulLeft (Ultrafilter.extend a p)
  have he : MeasurePreserving e R.measure R.measure := measurePreserving_mul_left ν _
  have hfree : ∀ᵐ z ∂W.measure, ∀ g : G, g ≠ 1 → W.act g z ≠ z := by
    apply Eventually.of_forall
    intro z g hg h
    have h' : a g * z.2 = z.2 := congrArg Prod.snd h
    exact hg (ha (mul_right_cancel (show a g * z.2 = a 1 * z.2 by
      rw [map_one,one_mul,h'])))
  let V := fun i ↦ (S i).prodCongr e
  have hV (i : ι) : MeasurePreserving (V i) W.measure W.measure := (hS i).prod he
  have hlim : FiniteRectangleLimit W p w (fun i ↦ V i) :=
    hl.prod_rotation hS e he (rotation_rectangle a ν p)
  obtain ⟨U,π,_,_,hU⟩ := free_two_sheet_extension hfree hp hw hV hlim
  let f : FactorMap W T := ⟨Prod.fst, measurePreserving_fst,fun _ ↦ rfl⟩
  exact ⟨U,⟨f.comp π⟩,hU⟩

/-- Every system in class C admits a support-generated extension, without
any hypothesis on the number of possible stabilizers. -/
theorem theorem4_2_cover {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (hw : ∀ i, 0 < w i) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ f, ultrafilterOperator T.koopmanRep p f =
      ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f) :
    letI : MeasurableSpace (G → Circle) := borel (G → Circle)
    ∃ U : Mixing.System G ((X × (G → Circle)) × Bool), Nonempty (FactorMap U T) ∧
      U.IsSupportGenerated (freeUltrafilters G) :=
  classC_support_generated_cover hp hw hS
    (finiteRectangleLimit_of_operator T p w (fun i ↦ S i) hS hlim)

end LightMixing
end
