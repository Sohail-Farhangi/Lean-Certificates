module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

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

/-! ## Mixing.VanDerCorput -/

/-! # The nested ultrafilter van der Corput lemma -/

section

open Filter Set
open scoped BigOperators Topology

namespace Mixing

/-- Ordered product of ultrafilters. The limit in the second variable is taken first. -/
def fubiniUltrafilter {A B : Type*} (p : Ultrafilter A) (q : Ultrafilter B) :
    Ultrafilter (A × B) :=
  p.bind (fun a => q.map (fun b => (a, b)))

theorem eventually_fubiniUltrafilter {A B : Type*} {p : Ultrafilter A}
    {q : Ultrafilter B} {P : A × B → Prop} :
    (∀ᶠ w in (fubiniUltrafilter p q : Filter (A × B)), P w) ↔
      ∀ᶠ a in (p : Filter A), ∀ᶠ b in (q : Filter B), P (a, b) :=
  Iff.rfl

theorem map_fubiniUltrafilter {A B C D : Type*} (p : Ultrafilter A)
    (q : Ultrafilter B) (f : A → C) (g : B → D) :
    (fubiniUltrafilter p q).map (Prod.map f g) = fubiniUltrafilter (p.map f) (q.map g) :=
  Ultrafilter.coe_injective rfl

@[simp]
theorem map_fubiniUltrafilter_fst {A B : Type*} (p : Ultrafilter A) (q : Ultrafilter B) :
    (fubiniUltrafilter p q).map Prod.fst = p := by
  apply Ultrafilter.coe_injective
  ext s
  change (∀ᶠ a in (p : Filter A), ∀ᶠ _ in (q : Filter B), a ∈ s) ↔ s ∈ (p : Filter A)
  change (∀ᶠ a in (p : Filter A), ∀ᶠ _ in (q : Filter B), a ∈ s) ↔
    ∀ᶠ a in (p : Filter A), a ∈ s
  exact eventually_congr (Filter.Eventually.of_forall fun _ => eventually_const)

@[simp]
theorem map_fubiniUltrafilter_snd {A B : Type*} (p : Ultrafilter A) (q : Ultrafilter B) :
    (fubiniUltrafilter p q).map Prod.snd = q := by
  apply Ultrafilter.coe_injective
  ext s
  change (∀ᶠ _ in (p : Filter A), ∀ᶠ b in (q : Filter B), b ∈ s) ↔ s ∈ (q : Filter B)
  exact eventually_const

/-- Iterated sampling with one ultrafilter for each coordinate. -/
def coordinateUltrafilter {S : Type*} :
    {n : ℕ} → (Fin n → Ultrafilter S) → Ultrafilter (Fin n → S)
  | 0, _ => pure Fin.elim0
  | n + 1, p =>
      (fubiniUltrafilter (p 0) (coordinateUltrafilter (fun i : Fin n => p i.succ))).map
        (fun v => Fin.cons v.1 v.2)

@[simp]
theorem map_coordinateUltrafilter {S : Type*} {n : ℕ} (p : Fin n → Ultrafilter S)
    (i : Fin n) : (coordinateUltrafilter p).map (fun a => a i) = p i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      change (coordinateUltrafilter p).map (fun a => a 0) = p 0
      rw [coordinateUltrafilter, Ultrafilter.map_map]
      change (fubiniUltrafilter (p 0) (coordinateUltrafilter (fun i : Fin n => p i.succ))).map
        Prod.fst = p 0
      exact map_fubiniUltrafilter_fst _ _
    | succ i =>
      have hk : i < n := Nat.lt_of_succ_lt_succ hi
      change (coordinateUltrafilter p).map (fun a => a (Fin.succ ⟨i, hk⟩)) = _
      rw [coordinateUltrafilter, Ultrafilter.map_map]
      change (fubiniUltrafilter (p 0) (coordinateUltrafilter (fun i : Fin n => p i.succ))).map
        ((fun a => a ⟨i, hk⟩) ∘ Prod.snd) = p (Fin.succ ⟨i, hk⟩)
      rw [← Ultrafilter.map_map, map_fubiniUltrafilter_snd, ih]

theorem map_coordinateUltrafilter_pair {S : Type*} {n : ℕ} (p : Fin n → Ultrafilter S)
    {i j : Fin n} (h : i < j) :
    (coordinateUltrafilter p).map (fun a => (a i, a j)) = fubiniUltrafilter (p i) (p j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ h).elim
      | succ j =>
        rw [coordinateUltrafilter, Ultrafilter.map_map]
        change (fubiniUltrafilter (p 0) (coordinateUltrafilter (fun k : Fin n => p k.succ))).map
          (Prod.map id (fun a => a j)) = _
        rw [map_fubiniUltrafilter, Ultrafilter.map_id, map_coordinateUltrafilter]
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ h).elim
      | succ j =>
        rw [coordinateUltrafilter, Ultrafilter.map_map]
        change (fubiniUltrafilter (p 0) (coordinateUltrafilter (fun k : Fin n => p k.succ))).map
          ((fun a => (a i, a j)) ∘ Prod.snd) = _
        rw [← Ultrafilter.map_map, map_fubiniUltrafilter_snd,
          ih (fun k : Fin n => p k.succ) (Fin.succ_lt_succ_iff.mp h)]

/-- A scalar ultrafilter limit, used only for families bounded in norm. -/
noncomputable def scalarUltralimit {A K : Type*} [TopologicalSpace K] [Nonempty K]
    (p : Ultrafilter A) (f : A → K) : K :=
  limUnder (p : Filter A) f

theorem tendsto_scalarUltralimit {A K : Type*} [NormedAddCommGroup K] [ProperSpace K]
    (p : Ultrafilter A) {f : A → K} {M : ℝ} (hb : ∀ a, ‖f a‖ ≤ M) :
    Tendsto f (p : Filter A) (𝓝 (scalarUltralimit p f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : K) M).ultrafilter_le_nhds' (p.map f)
    (Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun a =>
      Metric.mem_closedBall.mpr (by simpa using hb a)))
  exact ⟨z, hz⟩

theorem norm_scalarUltralimit_le {A K : Type*} [NormedAddCommGroup K] [ProperSpace K]
    (p : Ultrafilter A) {f : A → K} {M : ℝ} (hb : ∀ a, ‖f a‖ ≤ M) :
    ‖scalarUltralimit p f‖ ≤ M :=
  le_of_tendsto' (tendsto_scalarUltralimit p hb).norm hb

theorem tendsto_fubiniUltrafilter {A B Z : Type*} [TopologicalSpace Z]
    {p : Ultrafilter A} {q : Ultrafilter B} {f : A × B → Z} {g : A → Z} {z : Z}
    (hf : ∀ a, Tendsto (fun b => f (a, b)) (q : Filter B) (𝓝 (g a)))
    (hg : Tendsto g (p : Filter A) (𝓝 z)) :
    Tendsto f (fubiniUltrafilter p q : Filter (A × B)) (𝓝 z) := by
  refine tendsto_def.mpr fun s hs => ?_
  change ∀ᶠ w in (fubiniUltrafilter p q : Filter (A × B)), f w ∈ s
  rw [eventually_fubiniUltrafilter]
  obtain ⟨t, hts, ht, hzt⟩ := mem_nhds_iff.mp hs
  filter_upwards [hg.eventually (ht.mem_nhds hzt)] with a hat
  exact (hf a).eventually (mem_of_superset (ht.mem_nhds hat) hts)

theorem scalarUltralimit_fubini {A B K : Type*} [NormedAddCommGroup K] [ProperSpace K]
    (p : Ultrafilter A) (q : Ultrafilter B) {f : A × B → K}
    {M : ℝ} (hb : ∀ v, ‖f v‖ ≤ M) :
    scalarUltralimit (fubiniUltrafilter p q) f =
      scalarUltralimit p (fun a => scalarUltralimit q (fun b => f (a, b))) :=
  tendsto_nhds_unique (tendsto_scalarUltralimit _ hb) <|
    tendsto_fubiniUltrafilter
      (fun a => tendsto_scalarUltralimit q (fun b => hb (a, b)))
      (tendsto_scalarUltralimit p (fun a => norm_scalarUltralimit_le q (fun b => hb (a, b))))

private theorem tendsto_along_ultrafilter_map {A B Z : Type*} [TopologicalSpace Z]
    {p : Ultrafilter A} {q : Ultrafilter B} {f : A → B} {g : B → Z} {L : Filter Z}
    (hm : p.map f = q) (hg : Tendsto g (q : Filter B) L) :
    Tendsto (g ∘ f) (p : Filter A) L := by
  have hf : Tendsto f (p : Filter A) (q : Filter B) := by
    change Filter.map f (p : Filter A) ≤ (q : Filter B)
    rw [← Ultrafilter.coe_map, hm]
  exact hg.comp hf

private theorem map_fubini_middle {A B C D : Type*}
    (q : Ultrafilter A) (p : Ultrafilter B) (w : Ultrafilter C) (g : B → D) :
    (fubiniUltrafilter q (fubiniUltrafilter p w)).map (Prod.map id (Prod.map g id)) =
      fubiniUltrafilter q (fubiniUltrafilter (p.map g) w) := by
  rw [map_fubiniUltrafilter, map_fubiniUltrafilter, Ultrafilter.map_id, Ultrafilter.map_id]

private theorem norm_sum_sq_decomposition {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : Fin N → E) :
    ‖∑ i, v i‖ ^ 2 =
      (∑ i, ‖v i‖ ^ 2) + ∑ i, ∑ j ∈ Finset.univ.erase i, (inner ℂ (v i) (v j)).re := by
  classical
  conv_lhs => rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  change (∑ x, inner ℂ (v x) (∑ i, v i)).re = _
  simp only [inner_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (v i)
  change (inner ℂ (v i) (v i)).re = _ at h
  rw [← h, add_comm]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

/-- Lemma 10, with the coordinates before and after the selected one grouped into two blocks.
The ordered ultrafilter product takes limits from the innermost variable to the outermost.
Taking either block to be a one-point type covers the first or last coordinate. -/
theorem tendsto_inner_zero_of_fubini_correlations {A S B E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : Ultrafilter A) (p : Ultrafilter S) (w : Ultrafilter B)
    (x : A → S → B → E) (y : A → B → E)
    {X Y : ℝ} (hx : ∀ a s b, ‖x a s b‖ ≤ X) (hy : ∀ a b, ‖y a b‖ ≤ Y)
    (hc : Tendsto (fun v : A × ((S × S) × B) =>
        inner ℂ (x v.1 v.2.1.1 v.2.2) (x v.1 v.2.1.2 v.2.2))
      (fubiniUltrafilter q (fubiniUltrafilter (fubiniUltrafilter p p) w) : Filter _)
      (𝓝 0)) :
    Tendsto (fun v : A × (S × B) => inner ℂ (y v.1 v.2.2) (x v.1 v.2.1 v.2.2))
      (fubiniUltrafilter q (fubiniUltrafilter p w) : Filter _) (𝓝 0) := by
  classical
  let coeff (v : A × (S × B)) : ℂ := inner ℂ (y v.1 v.2.2) (x v.1 v.2.1 v.2.2)
  let P := fubiniUltrafilter q (fubiniUltrafilter p w)
  let L := scalarUltralimit P coeff
  have hprod (v : A × (S × B)) : ‖coeff v‖ ≤ Y * X :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul (hy v.1 v.2.2) (hx v.1 v.2.1 v.2.2) (norm_nonneg _)
        ((norm_nonneg _).trans (hy v.1 v.2.2)))
  have hL : Tendsto coeff (P : Filter _) (𝓝 L) := tendsto_scalarUltralimit P hprod
  suffices L = 0 by simpa only [← this] using hL
  have hbound (N : ℕ) (hN : 0 < N) : (N : ℝ) * ‖L‖ ^ 2 ≤ Y ^ 2 * X ^ 2 := by
    let reps := coordinateUltrafilter (fun _ : Fin N => p)
    let P' := fubiniUltrafilter q (fubiniUltrafilter reps w)
    let V (v : A × ((Fin N → S) × B)) (i : Fin N) := x v.1 (v.2.1 i) v.2.2
    let z (v : A × ((Fin N → S) × B)) := y v.1 v.2.2
    have hSingle (i : Fin N) : Tendsto (fun v => inner ℂ (z v) (V v i))
        (P' : Filter _) (𝓝 L) := by
      have hm : P'.map (Prod.map id (Prod.map (fun a => a i) id)) = P := by
        simp [P', P, reps, map_fubini_middle]
      exact tendsto_along_ultrafilter_map hm hL
    have hOrdered (i j : Fin N) (hij : i < j) :
        Tendsto (fun v => (inner ℂ (V v i) (V v j)).re) (P' : Filter _) (𝓝 0) := by
      have hm : P'.map (Prod.map id (Prod.map (fun a => (a i, a j)) id)) =
          fubiniUltrafilter q (fubiniUltrafilter (fubiniUltrafilter p p) w) := by
        dsimp only [P', reps]
        rw [map_fubini_middle, map_coordinateUltrafilter_pair _ hij]
      have h := (Complex.continuous_re.tendsto _).comp (tendsto_along_ultrafilter_map hm hc)
      simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, V, Complex.zero_re] using h
    have hDouble (i j : Fin N) (hij : i ≠ j) :
        Tendsto (fun v => (inner ℂ (V v i) (V v j)).re) (P' : Filter _) (𝓝 0) := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hOrdered i j h
      · convert hOrdered j i h using 1
        funext v
        exact inner_re_symm (𝕜 := ℂ) _ _
    let off (v : A × ((Fin N → S) × B)) :=
      ∑ i, ∑ j ∈ Finset.univ.erase i, (inner ℂ (V v i) (V v j)).re
    have hOff : Tendsto off (P' : Filter _) (𝓝 0) := by
      have hRow (i : Fin N) :
          Tendsto (fun v => ∑ j ∈ Finset.univ.erase i, (inner ℂ (V v i) (V v j)).re)
            (P' : Filter _) (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using
          tendsto_finsetSum (Finset.univ.erase i) (fun j hj =>
            hDouble i j (Finset.ne_of_mem_erase hj).symm)
      simpa only [off, Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun i _ => hRow i)
    let vSum (v : A × ((Fin N → S) × B)) := ∑ i, V v i
    have hs : Tendsto (fun v => inner ℂ (z v) (vSum v)) (P' : Filter _)
        (𝓝 ((N : ℂ) * L)) := by
      simpa [vSum, inner_sum, nsmul_eq_mul] using
        tendsto_finsetSum Finset.univ (fun i _ => hSingle i)
    have hGram (v : A × ((Fin N → S) × B)) : ‖vSum v‖ ^ 2 ≤ (N : ℝ) * X ^ 2 + off v := by
      have hDiag : (∑ i : Fin N, ‖V v i‖ ^ 2) ≤ (N : ℝ) * X ^ 2 := by
        calc
          _ ≤ ∑ _i : Fin N, X ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hx v.1 (v.2.1 i) v.2.2) _
          _ = _ := by simp [nsmul_eq_mul]
      exact (norm_sum_sq_decomposition (V v)).le.trans (add_le_add_left hDiag _)
    have hCauchy (v : A × ((Fin N → S) × B)) :
        ‖inner ℂ (z v) (vSum v)‖ ^ 2 ≤ Y ^ 2 * ((N : ℝ) * X ^ 2 + off v) := calc
      _ ≤ (‖z v‖ * ‖vSum v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
      _ = ‖z v‖ ^ 2 * ‖vSum v‖ ^ 2 := mul_pow _ _ _
      _ ≤ Y ^ 2 * ‖vSum v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hy _ _) _) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hGram v) (sq_nonneg _)
    have hrhs : Tendsto (fun v => Y ^ 2 * ((N : ℝ) * X ^ 2 + off v))
        (P' : Filter _) (𝓝 (Y ^ 2 * ((N : ℝ) * X ^ 2))) := by
      simpa only [add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add hOff)
    have h := le_of_tendsto_of_tendsto' (hs.norm.pow 2) hrhs hCauchy
    rw [norm_mul, Complex.norm_natCast, mul_pow] at h
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hN : 0 < (N : ℝ))).mp
    convert h using 1 <;> ring
  by_contra hz
  have hPos : 0 < ‖L‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  obtain ⟨N, hN⟩ := exists_nat_gt (Y ^ 2 * X ^ 2 / ‖L‖ ^ 2)
  have hNpos : 0 < N := Nat.cast_pos.mp
    ((div_nonneg (mul_nonneg (sq_nonneg Y) (sq_nonneg X)) hPos.le).trans_lt hN)
  exact ((div_lt_iff₀ hPos).mp hN).not_ge (hbound N hNpos)

/-- The first-coordinate case of Lemma 10, used in the proof of Lemma 11. -/
theorem tendsto_inner_zero_of_fubini_correlations_first {S B E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : Ultrafilter S) (w : Ultrafilter B)
    (x : S → B → E) (y : B → E)
    {X Y : ℝ} (hx : ∀ s b, ‖x s b‖ ≤ X) (hy : ∀ b, ‖y b‖ ≤ Y)
    (hc : Tendsto (fun v : (S × S) × B => inner ℂ (x v.1.1 v.2) (x v.1.2 v.2))
      (fubiniUltrafilter (fubiniUltrafilter p p) w : Filter _) (𝓝 0)) :
    Tendsto (fun v : S × B => inner ℂ (y v.2) (x v.1 v.2))
      (fubiniUltrafilter p w : Filter _) (𝓝 0) := by
  have h := tendsto_inner_zero_of_fubini_correlations (pure ()) p w (fun _ => x)
    (fun _ => y) (fun _ => hx) (fun _ => hy)
    (tendsto_fubiniUltrafilter (fun _ => hc) tendsto_const_nhds)
  have hm : (fubiniUltrafilter p w).map (fun v => ((), v)) =
      fubiniUltrafilter (pure ()) (fubiniUltrafilter p w) := by
    apply Ultrafilter.coe_injective
    rfl
  exact tendsto_along_ultrafilter_map hm h

/-- The one-variable van der Corput consequence used for product joinings. -/
theorem tendsto_inner_zero_of_fubini_correlations_single {S E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (p : Ultrafilter S)
    (x : S → E) {C : ℝ} (hx : ∀ s, ‖x s‖ ≤ C)
    (hc : Tendsto (fun v : S × S => inner ℂ (x v.1) (x v.2))
      (fubiniUltrafilter p p : Filter _) (𝓝 0)) (z : E) :
    Tendsto (fun s => inner ℂ z (x s)) (p : Filter _) (𝓝 0) := by
  let w : Ultrafilter Unit := pure ()
  have hCorr : Tendsto (fun v : (S × S) × Unit => inner ℂ (x v.1.1) (x v.1.2))
      (fubiniUltrafilter (fubiniUltrafilter p p) w : Filter _) (𝓝 0) :=
    tendsto_fubiniUltrafilter (fun _ => tendsto_const_nhds) hc
  have h := tendsto_inner_zero_of_fubini_correlations_first p w
    (fun s _ => x s) (fun _ => z) (fun s _ => hx s) (fun _ => le_rfl) hCorr
  have hm : p.map (fun s => (s, ())) = fubiniUltrafilter p w := by
    apply Ultrafilter.coe_injective
    rfl
  exact tendsto_along_ultrafilter_map
    (g := fun v : S × Unit => inner ℂ z (x v.1)) hm h

/-- Hilbert coefficients give convergence for the weak topology. -/
theorem tendsto_weakSpace_of_tendsto_inner {I E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {l : Filter I} {f : I → E} {v : E}
    (h : ∀ z, Tendsto (fun i => inner ℂ z (f i)) l (𝓝 (inner ℂ z v))) :
    Tendsto (fun i => toWeakSpace ℂ E (f i)) l (𝓝 (toWeakSpace ℂ E v)) := by
  have hB : Function.Injective (topDualPairing ℂ E).flip := by
    intro x y hxy
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
    intro a
    exact DFunLike.congr_fun hxy a
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto _ hB).2 ?_
  intro a
  change Tendsto (fun i => a (f i)) l (𝓝 (a v))
  obtain ⟨z, rfl⟩ := (InnerProductSpace.toDual ℂ E).surjective a
  exact h z

/-- The weak-limit conclusion of Lemma 10. -/
theorem tendsto_weak_zero_of_fubini_correlations {A S B E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (q : Ultrafilter A) (p : Ultrafilter S) (w : Ultrafilter B)
    (x : A → S → B → E) {X : ℝ} (hx : ∀ a s b, ‖x a s b‖ ≤ X)
    (hc : Tendsto (fun v : A × ((S × S) × B) =>
        inner ℂ (x v.1 v.2.1.1 v.2.2) (x v.1 v.2.1.2 v.2.2))
      (fubiniUltrafilter q (fubiniUltrafilter (fubiniUltrafilter p p) w) : Filter _)
      (𝓝 0)) :
    Tendsto (fun v : A × (S × B) => toWeakSpace ℂ E (x v.1 v.2.1 v.2.2))
      (fubiniUltrafilter q (fubiniUltrafilter p w) : Filter _) (𝓝 0) := by
  rw [← map_zero (toWeakSpace ℂ E)]
  apply tendsto_weakSpace_of_tendsto_inner
  intro z
  simpa only [inner_zero_right] using
    tendsto_inner_zero_of_fubini_correlations q p w x (fun _ _ => z) hx
      (fun _ _ => le_rfl) hc

end Mixing
end

/-! ## Mixing.JoiningCorrelation -/

/-! # Van der Corput for correlations of a joining -/

section

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology

namespace Mixing

/-- A bounded measurable representative of an essentially bounded complex function. -/
structure BoundedObservable (X : Type*) [MeasurableSpace X] where
  toFun : X → ℂ
  measurable : Measurable toFun
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_le : ∀ x, ‖toFun x‖ ≤ bound

namespace BoundedObservable

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

instance : CoeFun (BoundedObservable X) (fun _ => X → ℂ) :=
  ⟨toFun⟩

/-- The product of bounded measurable functions. -/
def mul (f g : BoundedObservable X) : BoundedObservable X where
  toFun x := f x * g x
  measurable := f.measurable.mul g.measurable
  bound := f.bound * g.bound
  bound_nonneg := mul_nonneg f.bound_nonneg g.bound_nonneg
  norm_le x := by
    rw [norm_mul]
    exact mul_le_mul (f.norm_le x) (g.norm_le x) (norm_nonneg _) f.bound_nonneg

/-- The difference of bounded measurable functions. -/
def sub (f g : BoundedObservable X) : BoundedObservable X where
  toFun x := f x - g x
  measurable := f.measurable.sub g.measurable
  bound := f.bound + g.bound
  bound_nonneg := add_nonneg f.bound_nonneg g.bound_nonneg
  norm_le x := (norm_sub_le _ _).trans (add_le_add (f.norm_le x) (g.norm_le x))

/-- The constant observable. -/
noncomputable def const (c : ℂ) : BoundedObservable X where
  toFun _ := c
  measurable := measurable_const
  bound := ‖c‖
  bound_nonneg := norm_nonneg c
  norm_le _ := le_rfl

/-- Pointwise complex conjugation. -/
def conjugate (f : BoundedObservable X) : BoundedObservable X where
  toFun x := conj (f x)
  measurable := Complex.continuous_conj.measurable.comp f.measurable
  bound := f.bound
  bound_nonneg := f.bound_nonneg
  norm_le x := by simpa using f.norm_le x

/-- Pullback along a measurable map. -/
def comp (f : BoundedObservable Y) (π : X → Y) (hπ : Measurable π) : BoundedObservable X where
  toFun x := f (π x)
  measurable := f.measurable.comp hπ
  bound := f.bound
  bound_nonneg := f.bound_nonneg
  norm_le x := f.norm_le (π x)

/-- Finite products of bounded observables. -/
def prod {ι : Type*} (s : Finset ι) (f : ι → BoundedObservable X) :
    BoundedObservable X where
  toFun x := ∏ i ∈ s, f i x
  measurable := Finset.measurable_prod s (fun i _ => (f i).measurable)
  bound := ∏ i ∈ s, (f i).bound
  bound_nonneg := Finset.prod_nonneg (fun i _ => (f i).bound_nonneg)
  norm_le x := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (f i).norm_le x)

@[simp] theorem mul_apply (f g : BoundedObservable X) (x : X) : f.mul g x = f x * g x := rfl
@[simp] theorem sub_apply (f g : BoundedObservable X) (x : X) : f.sub g x = f x - g x := rfl
@[simp] theorem const_apply (c : ℂ) (x : X) : (const c : BoundedObservable X) x = c := rfl
@[simp] theorem conjugate_apply (f : BoundedObservable X) (x : X) :
    f.conjugate x = conj (f x) := rfl
@[simp] theorem comp_apply (f : BoundedObservable Y) (π : X → Y) (hπ : Measurable π) (x : X) :
    f.comp π hπ x = f (π x) := rfl
@[simp] theorem prod_apply {ι : Type*} (s : Finset ι) (f : ι → BoundedObservable X) (x : X) :
    prod s f x = ∏ i ∈ s, f i x := rfl

theorem memLp (f : BoundedObservable X) (μ : Measure X) [IsFiniteMeasure μ] (p : ENNReal) :
    MemLp f p μ :=
  MemLp.of_bound f.measurable.aestronglyMeasurable f.bound (Eventually.of_forall f.norm_le)

theorem integrable (f : BoundedObservable X) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ :=
  memLp_one_iff_integrable.mp (f.memLp μ 1)

/-- Regard a bounded observable as a vector in the probability-space Hilbert space. -/
noncomputable def l2 (f : BoundedObservable X) (μ : Measure X) [IsFiniteMeasure μ] :
    Lp ℂ 2 μ :=
  (f.memLp μ 2).toLp f

theorem coe_l2 (f : BoundedObservable X) (μ : Measure X) [IsFiniteMeasure μ] :
    f.l2 μ =ᵐ[μ] f :=
  (f.memLp μ 2).coeFn_toLp

theorem norm_l2_le (f : BoundedObservable X) (μ : Measure X) [IsProbabilityMeasure μ] :
    ‖f.l2 μ‖ ≤ f.bound := by
  have h := Lp.norm_le_of_ae_bound (f := f.l2 μ) f.bound_nonneg
    ((f.coe_l2 μ).mono fun x h => h ▸ f.norm_le x)
  simpa [measureUnivNNReal, measure_univ] using h

theorem inner_l2 (f g : BoundedObservable X) (μ : Measure X) [IsFiniteMeasure μ] :
    inner ℂ (f.l2 μ) (g.l2 μ) = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coe_l2 μ, g.coe_l2 μ] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply']

theorem norm_integral_le (f : BoundedObservable X) (μ : Measure X) [IsProbabilityMeasure μ] :
    ‖∫ x, f x ∂μ‖ ≤ f.bound := by
  simpa using norm_integral_le_of_norm_le_const
    (Eventually.of_forall f.norm_le : ∀ᵐ x ∂μ, ‖f x‖ ≤ f.bound)

theorem integral_comp_of_preserving (f : BoundedObservable Y)
    {μ : Measure X} {ν : Measure Y} {π : X → Y} (hπ : MeasurePreserving π μ ν) :
    (∫ x, f (π x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hπ.map_eq]
  exact (integral_map hπ.measurable.aemeasurable f.measurable.aestronglyMeasurable).symm

end BoundedObservable

namespace System

variable {G X : Type*} [Group G] [MeasurableSpace X]

/-- The translate of a bounded observable by the system action. -/
def translated (S : System G X) (g : G) (f : BoundedObservable X) : BoundedObservable X :=
  f.comp (S.act g) (S.preserves g).measurable

@[simp] theorem translated_apply (S : System G X) (g : G) (f : BoundedObservable X) (x : X) :
    S.translated g f x = f (S.act g x) := rfl

@[simp] theorem translated_bound (S : System G X) (g : G) (f : BoundedObservable X) :
    (S.translated g f).bound = f.bound := rfl

end System

section Joining

variable {G X Y Z : Type*} [CommGroup G]
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The coefficient formulation of U-mixing on bounded observables. -/
def HasMixingCorrelations (R : System G Z) (U : Set (Ultrafilter G)) : Prop :=
  ∀ p ∈ U, ∀ f h : BoundedObservable Z,
    Tendsto (fun g => ∫ z, conj (f z) * h (R.act g z) ∂R.measure) (p : Filter G)
      (𝓝 (conj (∫ z, f z ∂R.measure) * ∫ z, h z ∂R.measure))

private def translatedProduct {n : ℕ}
    (T : System G X) (f : Fin n → BoundedObservable X) (g : Fin n → G) : BoundedObservable X :=
  BoundedObservable.prod Finset.univ (fun i => T.translated (g i) (f i))

private def joiningTest {n : ℕ} (T : System G X)
    (f : Fin n → BoundedObservable X) (F : BoundedObservable Y) (g : Fin n → G) :
    BoundedObservable (X × Y) :=
  ((translatedProduct T f g).comp Prod.fst measurable_fst).mul
    (F.comp Prod.snd measurable_snd)

private def joiningTest₃ {n : ℕ} (T : System G X)
    (f : Fin n → BoundedObservable X) (F : BoundedObservable Y) (H : BoundedObservable Z)
    (g : Fin n → G) : BoundedObservable ((X × Y) × Z) :=
  ((joiningTest T f F g).comp Prod.fst measurable_fst).mul
    (H.comp Prod.snd measurable_snd)

/-- A two-coordinate correlation at the given translates. -/
noncomputable def joiningCorrelation {n : ℕ} (T : System G X) (σ : Measure (X × Y))
    (f : Fin n → BoundedObservable X) (F : BoundedObservable Y) (g : Fin n → G) : ℂ :=
  ∫ w, (∏ i, f i (T.act (g i) w.1)) * F w.2 ∂σ

/-- A three-coordinate correlation at the given translates. -/
noncomputable def joiningCorrelation₃ {n : ℕ} (T : System G X) (τ : Measure ((X × Y) × Z))
    (f : Fin n → BoundedObservable X) (F : BoundedObservable Y) (H : BoundedObservable Z)
    (g : Fin n → G) : ℂ :=
  ∫ w, (∏ i, f i (T.act (g i) w.1.1)) * F w.1.2 * H w.2 ∂τ

private theorem norm_joiningCorrelation_le {n : ℕ} (T : System G X) (σ : Measure (X × Y))
    [IsProbabilityMeasure σ] (f : Fin n → BoundedObservable X) (F : BoundedObservable Y)
    (g : Fin n → G) :
    ‖joiningCorrelation T σ f F g‖ ≤ (∏ i, (f i).bound) * F.bound :=
  (joiningTest T f F g).norm_integral_le σ

private theorem diff_joiningCorrelation₃ {n : ℕ}
    {T : System G X} {S : System G Y} {R : System G Z}
    {σ : Measure (X × Y)} {τ : Measure ((X × Y) × Z)}
    {hσ : IsJoining T S σ} (hτ : IsJoining hσ.system R τ)
    (f : Fin n → BoundedObservable X) (F : BoundedObservable Y) (H : BoundedObservable Z)
    (c : ℂ) (g : Fin n → G) :
    joiningCorrelation₃ T τ f F (H.sub (BoundedObservable.const c)) g =
      joiningCorrelation₃ T τ f F H g - joiningCorrelation T σ f F g * c := by
  let := hτ.probability
  let v := joiningTest T f F g
  let vc := v.comp Prod.fst (measurable_fst (β := Z))
  let C : BoundedObservable ((X × Y) × Z) := BoundedObservable.const c
  change (∫ w, v w.1 * (H w.2 - c) ∂τ) =
    (∫ w, v w.1 * H w.2 ∂τ) - (∫ w, v w ∂σ) * c
  simp_rw [mul_sub]
  have hfirst : Integrable (fun w : (X × Y) × Z => v w.1 * H w.2) τ :=
    (joiningTest₃ T f F H g).integrable τ
  have hsecond : Integrable (fun w : (X × Y) × Z => v w.1 * c) τ :=
    (vc.mul C).integrable τ
  rw [integral_sub hfirst hsecond]
  rw [integral_mul_const, v.integral_comp_of_preserving hτ.fst]
  rfl

private theorem joiningCorrelation₃_empty
    {T : System G X} {S : System G Y} {R : System G Z}
    {σ : Measure (X × Y)} {τ : Measure ((X × Y) × Z)}
    {hσ : IsJoining T S σ} (hτ : IsJoining hσ.system R τ)
    (hDisjoint : Disjoint S R) (f : Fin 0 → BoundedObservable X)
    (F : BoundedObservable Y) (H : BoundedObservable Z) (g : Fin 0 → G) :
    joiningCorrelation₃ T τ f F H g =
      joiningCorrelation T σ f F g * ∫ z, H z ∂R.measure := by
  let idR : FactorMap R R := ⟨id, MeasurePreserving.id _, fun _ => rfl⟩
  have hmap := hDisjoint _ (hτ.map hσ.sndFactor idR)
  have hπ : MeasurePreserving (fun w : (X × Y) × Z => (w.1.2, w.2))
      τ (S.measure.prod R.measure) :=
    ⟨measurable_snd.comp measurable_fst |>.prodMk measurable_snd, hmap⟩
  let φ := (F.comp Prod.fst (measurable_fst (β := Z))).mul
    (H.comp Prod.snd (measurable_snd (α := Y)))
  have h₃ := φ.integral_comp_of_preserving hπ
  have h₂ := F.integral_comp_of_preserving hσ.snd
  simpa [joiningCorrelation₃, joiningCorrelation, joiningTest₃,
    joiningTest, translatedProduct, φ, h₂, integral_prod_mul] using h₃

private def orbitPair (T : System G X) (d : G) (f : BoundedObservable X) :
    BoundedObservable X :=
  f.conjugate.mul (T.translated d f)

private def joiningShift {n : ℕ}
    {T : System G X} {S : System G Y} {R : System G Z}
    {σ : Measure (X × Y)} {τ : Measure ((X × Y) × Z)}
    {hσ : IsJoining T S σ} (hτ : IsJoining hσ.system R τ)
    (f : Fin n → BoundedObservable X) (F : BoundedObservable Y) (H : BoundedObservable Z)
    (a : G) (g : Fin n → G) : BoundedObservable ((X × Y) × Z) :=
  (joiningTest₃ T f F H g).comp (hσ.system.prodAct R a⁻¹)
    (hτ.invariant a⁻¹).measurable

private theorem act_mul_at {M : Type*} [MeasurableSpace M]
    (Q : System G M) (g h : G) (x : M) : Q.act (g * h) x = Q.act g (Q.act h x) :=
  congrFun (Q.act_mul g h) x

private theorem joiningShift_first
    {T : System G X} {S : System G Y} {R : System G Z}
    {σ : Measure (X × Y)} {τ : Measure ((X × Y) × Z)}
    {hσ : IsJoining T S σ} (hτ : IsJoining hσ.system R τ)
    {n : ℕ} (f : Fin (n + 1) → BoundedObservable X)
    (F : BoundedObservable Y) (H : BoundedObservable Z) (a : G) (g : Fin n → G) :
    (∫ w, f 0 w.1.1 * joiningShift hτ (Fin.tail f) F H a g w ∂τ) =
      joiningCorrelation₃ T τ f F H (Fin.cons a g) := by
  change _ = ∫ w, joiningTest₃ T f F H (Fin.cons a g) w ∂τ
  rw [← (joiningTest₃ T f F H (Fin.cons a g)).integral_comp_of_preserving
    (hτ.invariant a⁻¹)]
  congr 1
  funext w
  simp only [joiningShift, joiningTest₃, joiningTest, translatedProduct, IsJoining.system,
    System.prodAct, BoundedObservable.comp_apply, BoundedObservable.prod_apply,
    BoundedObservable.mul_apply, System.translated_apply, Prod.map_fst, Prod.map_snd]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, ← act_mul_at, mul_inv_cancel,
    T.act_one, id_eq]
  ring

private theorem joiningShift_pair
    {T : System G X} {S : System G Y} {R : System G Z}
    {σ : Measure (X × Y)} {τ : Measure ((X × Y) × Z)}
    {hσ : IsJoining T S σ} (hτ : IsJoining hσ.system R τ)
    {n : ℕ} (f : Fin n → BoundedObservable X)
    (F : BoundedObservable Y) (H : BoundedObservable Z) (r t : G) (g : Fin n → G) :
    (∫ w, conj (joiningShift hτ f F H r g w) * joiningShift hτ f F H t g w ∂τ) =
      joiningCorrelation₃ T τ (fun i => orbitPair T (t⁻¹ * r) (f i))
        (orbitPair S (t⁻¹ * r) F) (orbitPair R (t⁻¹ * r) H) g := by
  let v := (joiningShift hτ f F H r g).conjugate.mul (joiningShift hτ f F H t g)
  change (∫ w, v w ∂τ) = _
  rw [← v.integral_comp_of_preserving (hτ.invariant r)]
  unfold joiningCorrelation₃
  congr 1
  funext w
  simp only [v, joiningShift, joiningTest₃, joiningTest, translatedProduct, orbitPair,
    IsJoining.system, System.prodAct, BoundedObservable.comp_apply, BoundedObservable.conjugate_apply,
    BoundedObservable.prod_apply, BoundedObservable.mul_apply, System.translated_apply,
    Prod.map_fst, Prod.map_snd, ← act_mul_at, inv_mul_cancel,
    T.act_one, S.act_one, R.act_one, id_eq]
  simp only [map_mul, map_prod, Finset.prod_mul_distrib]
  have hcomm (i : Fin n) :
      T.act ((t⁻¹ * r) * g i) w.1.1 = T.act (g i * (t⁻¹ * r)) w.1.1 := by
    rw [mul_comm (t⁻¹ * r)]
  simp only [hcomm]
  ring

private theorem tendsto_orbitPair_mean_zero
    {R : System G Z} {U : Set (Ultrafilter G)} (hMix : HasMixingCorrelations R U)
    {p : Ultrafilter G} (hp : p ∈ U) (H : BoundedObservable Z)
    (hMean : ∫ z, H z ∂R.measure = 0) (r : G) :
    Tendsto (fun t => ∫ z, orbitPair R (t⁻¹ * r) H z ∂R.measure)
      (p : Filter G) (𝓝 0) := by
  let Hr := R.translated r H
  have h := (Complex.continuous_conj.tendsto _).comp (hMix p hp Hr H)
  have heq (t : G) :
      conj (∫ z, conj (Hr z) * H (R.act t z) ∂R.measure) =
        ∫ z, orbitPair R (t⁻¹ * r) H z ∂R.measure := by
    rw [← (orbitPair R (t⁻¹ * r) H).integral_comp_of_preserving (R.preserves t)]
    rw [← integral_conj]
    congr 1
    funext z
    have hact : R.act (t⁻¹ * r) (R.act t z) = R.act r z := calc
      _ = R.act ((t⁻¹ * r) * t) z := congrFun (R.act_mul _ _).symm z
      _ = _ := by rw [mul_comm t⁻¹ r, mul_assoc, inv_mul_cancel, mul_one]
    simp only [orbitPair, Hr, BoundedObservable.mul_apply, BoundedObservable.conjugate_apply,
      System.translated_apply, map_mul, starRingEnd_self_apply, hact]
    exact mul_comm _ _
  simpa only [Function.comp_def, heq, hMean, mul_zero, map_zero] using h

/-- Factorization of the ordered scalar ultralimits of the joining correlations in Lemma 11.
The indices are ordered from the outermost limit to the innermost limit. -/
theorem tendsto_joiningCorrelation₃
    {T : System G X} {S : System G Y} {R : System G Z}
    {σ : Measure (X × Y)} {τ : Measure ((X × Y) × Z)}
    {hσ : IsJoining T S σ} (hτ : IsJoining hσ.system R τ)
    {U : Set (Ultrafilter G)} (hMix : HasMixingCorrelations R U) (hDisjoint : Disjoint S R)
    {n : ℕ} (p : Fin n → Ultrafilter G) (hp : ∀ i, p i ∈ U)
    (f : Fin n → BoundedObservable X) (F : BoundedObservable Y) (H : BoundedObservable Z) :
    Tendsto (joiningCorrelation₃ T τ f F H) (coordinateUltrafilter p : Filter _)
      (𝓝 (scalarUltralimit (coordinateUltrafilter p) (joiningCorrelation T σ f F) *
        ∫ z, H z ∂R.measure)) := by
  let := hσ.probability
  let := hτ.probability
  induction n generalizing F H with
  | zero =>
    have h := (tendsto_scalarUltralimit (coordinateUltrafilter p)
      (norm_joiningCorrelation_le T σ f F)).mul
      (tendsto_const_nhds (x := ∫ z, H z ∂R.measure))
    convert h using 1
    funext g
    exact joiningCorrelation₃_empty hτ hDisjoint f F H g
  | succ n ih =>
    let w := coordinateUltrafilter (fun i : Fin n => p i.succ)
    let c := ∫ z, H z ∂R.measure
    let H₀ := H.sub (BoundedObservable.const c)
    have hMean : ∫ z, H₀ z ∂R.measure = 0 := by
      have hH : Integrable (fun z => H z) R.measure := H.integrable _
      have hC : Integrable (fun _ : Z => c) R.measure := integrable_const c
      change (∫ z, H z - c ∂R.measure) = 0
      rw [integral_sub hH hC]
      simp [c]
    have centered : Tendsto (joiningCorrelation₃ T τ f F H₀)
        (coordinateUltrafilter p : Filter _) (𝓝 0) := by
      let Y₀ := (f 0).conjugate.comp (fun v : (X × Y) × Z => v.1.1)
        (measurable_fst.comp measurable_fst)
      let y (_ : Fin n → G) := Y₀.l2 τ
      let x (a : G) (g : Fin n → G) := (joiningShift hτ (Fin.tail f) F H₀ a g).l2 τ
      have hx (a : G) (g : Fin n → G) :
          ‖x a g‖ ≤ (∏ i : Fin n, (f i.succ).bound) * F.bound * H₀.bound :=
        (joiningShift hτ (Fin.tail f) F H₀ a g).norm_l2_le τ
      have hy (g : Fin n → G) : ‖y g‖ ≤ (f 0).bound := Y₀.norm_l2_le τ
      let A (v : G × G) :=
        scalarUltralimit w (joiningCorrelation T σ
          (fun i => orbitPair T (v.2⁻¹ * v.1) (f i.succ)) (orbitPair S (v.2⁻¹ * v.1) F))
      let B (v : G × G) := ∫ z, orbitPair R (v.2⁻¹ * v.1) H₀ z ∂R.measure
      have hA (v : G × G) :
          ‖A v‖ ≤ (∏ i : Fin n, (f i.succ).bound * (f i.succ).bound) * (F.bound * F.bound) :=
        norm_scalarUltralimit_le w (norm_joiningCorrelation_le T σ _ _)
      have hAB : Tendsto (fun v => A v * B v)
          (fubiniUltrafilter (p 0) (p 0) : Filter _) (𝓝 0) := by
        apply tendsto_fubiniUltrafilter (g := fun _ => 0) _ tendsto_const_nhds
        intro r
        exact Filter.isBoundedUnder_le_mul_tendsto_zero
          ⟨_, eventually_map.mpr (Eventually.of_forall fun t => hA (r, t))⟩
          (tendsto_orbitPair_mean_zero hMix (hp 0) H₀ hMean r)
      have hPair : Tendsto (fun v : (G × G) × (Fin n → G) =>
          inner ℂ (x v.1.1 v.2) (x v.1.2 v.2))
          (fubiniUltrafilter (fubiniUltrafilter (p 0) (p 0)) w : Filter _) (𝓝 0) := by
        apply tendsto_fubiniUltrafilter (g := fun v => A v * B v) _ hAB
        intro v
        simp only [x, BoundedObservable.inner_l2, joiningShift_pair]
        exact ih (Fin.tail p) (fun i => hp i.succ)
          (fun i => orbitPair T (v.2⁻¹ * v.1) (f i.succ))
          (orbitPair S (v.2⁻¹ * v.1) F) (orbitPair R (v.2⁻¹ * v.1) H₀)
      have hVdc := tendsto_inner_zero_of_fubini_correlations_first (p 0) w x y hx hy hPair
      rw [coordinateUltrafilter, Ultrafilter.coe_map, tendsto_map'_iff]
      simpa only [x, y, Y₀, w, BoundedObservable.inner_l2, BoundedObservable.comp_apply,
        BoundedObservable.conjugate_apply, starRingEnd_self_apply, joiningShift_first,
        Function.comp_def]
        using hVdc
    have hProd := (tendsto_scalarUltralimit (coordinateUltrafilter p)
      (norm_joiningCorrelation_le T σ f F)).mul (tendsto_const_nhds (x := c))
    have hTotal := centered.add hProd
    simpa only [H₀, diff_joiningCorrelation₃ hτ, sub_add_cancel, zero_add, c] using hTotal

end Joining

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

/-! ## Mixing.SystemMixing -/

section

namespace Mixing

open MeasureTheory Filter
open scoped ComplexConjugate Topology

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]

theorem System.hasMixingCorrelations {S : System G X} {P : Set (Ultrafilter G)}
    (h : S.IsUMixing P) : HasMixingCorrelations S P := by
  intro p hp f k
  have heq : (fun g ↦ inner ℂ (f.l2 S.measure) (S.koopmanRep g (k.l2 S.measure))) =
      fun g ↦ ∫ x, conj (f x) * k (S.act g x) ∂S.measure := by
    funext g
    rw [L2.inner_def]
    apply integral_congr_ae
    have hcomp : S.koopmanRep g (k.l2 S.measure) =ᵐ[S.measure] fun x ↦ k (S.act g x) :=
      (Lp.coeFn_compMeasurePreserving _ (S.preserves g)).trans
        ((S.preserves g).quasiMeasurePreserving.ae_eq_comp (k.coe_l2 S.measure))
    filter_upwards [f.coe_l2 S.measure, hcomp] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply']
  have hlim := (S.isUMixing_iff_lp_correlations P).mp h p hp (f.l2 S.measure) (k.l2 S.measure)
  rw [heq, integral_congr_ae (f.coe_l2 S.measure), integral_congr_ae (k.coe_l2 S.measure)] at hlim
  exact hlim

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
