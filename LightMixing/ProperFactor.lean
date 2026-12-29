module

public import LightMixing.BernoulliProducts
public import LightMixing.Cocycles
public import LightMixing.Covers
public import LightMixing.MildExample
public import LightMixing.ReplacementJoining
public import LightMixing.SignConjugates
public import LightMixing.SupportFactors
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-! ## LightMixing.DegreeSheets -/

/-! # Recovering the point of departure in a two-sheeted extension -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology

namespace LightMixing

variable {G Z X : Type*} [CommGroup G] [MeasurableSpace Z] [StandardBorelSpace Z]
    {T : Mixing.System G Z}

/-- If the point of departure is the sole member of its row without a partner,
the support factor recovers every event. No measurability of the set-valued
map is needed beyond the hitting tests. -/
theorem support_generated_of_unique_unpaired (τ : Z → Z)
    (hτ : Measurable τ) (hi : Function.Involutive τ)
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G) (F : Z → Set Z)
    (hrow : ∀ᵐ z ∂T.measure, (F z).Finite ∧ z ∈ F z ∧ τ z ∉ F z ∧
      ∀ y ∈ F z, y ≠ z → τ y ∈ F z)
    (hhit : ∀ A : Set Z, ∀ hA : MeasurableSet A,
      ∀ᵐ z ∂T.measure, 0 < T.eventLimit p hA z ↔ ∃ y ∈ F z, y ∈ A) :
    T.IsSupportGenerated (freeUltrafilters G) := by
  let := upgradeStandardBorel Z
  apply le_antisymm (T.supportSigma_le _)
  intro A hA
  let 𝒜 := TopologicalSpace.countableBasis Z
  have hm (B : 𝒜) : MeasurableSet B.val :=
    (TopologicalSpace.isOpen_of_mem_countableBasis B.property).measurableSet
  let U : 𝒜 → Set Z := fun B ↦
    {z | 0 < T.eventLimit p (hA.inter (hm B)) z} \
    {z | 0 < T.eventLimit p (hτ (hm B)) z}
  have hU (B : 𝒜) : MeasurableSet[T.supportSigma (freeUltrafilters G)] (U B) :=
    (T.supportSigma_measurableSet_pos _ hp _).diff (T.supportSigma_measurableSet_pos _ hp _)
  apply T.supportSigma_measurableSet_of_ae_eq _ hA (MeasurableSet.iUnion hU)
  rw [eventuallyEqSet_iff]
  filter_upwards [hrow, ae_all_iff.mpr (fun B : 𝒜 ↦ hhit _ (hA.inter (hm B))),
    ae_all_iff.mpr (fun B : 𝒜 ↦ hhit _ (hτ (hm B)))] with z hz hl hr
  obtain ⟨hfin,hz,ht,hpair⟩ := hz
  constructor
  · intro hzA
    have hn : z ∉ τ '' F z := by
      rintro ⟨y,hy,rfl⟩
      exact ht (by rwa [hi y])
    obtain ⟨B,hB,hzB,hsub⟩ := (TopologicalSpace.isBasis_countableBasis Z).mem_nhds_iff.mp
      ((hfin.image τ).isClosed.isOpen_compl.mem_nhds hn)
    refine mem_iUnion.mpr ⟨⟨B,hB⟩, (hl _).mpr ⟨z,hz,hzA,hzB⟩, ?_⟩
    intro h
    obtain ⟨y,hy,hyB⟩ := (hr ⟨B,hB⟩).mp h
    exact hsub hyB ⟨y,hy,rfl⟩
  · intro h
    obtain ⟨B,hpos,hneg⟩ := mem_iUnion.mp h
    obtain ⟨y,hy,hyA,hyB⟩ := (hl B).mp hpos
    by_cases e : y = z
    · rwa [← e]
    exact (hneg ((hr B).mpr ⟨τ y,hpair y hy e,by rwa [mem_preimage, hi y]⟩)).elim

/-- The support of the two-sheet kernel consists of the source and both signs
over every other member of the finite base row. -/
def twoSheetRow (F : X → Set X) (z : X × Bool) : Set (X × Bool) :=
  {y | y = z ∨ y.1 ∈ F z.1 ∧ y.1 ≠ z.1}

variable [MeasurableSpace X] [StandardBorelSpace X]

theorem twoSheet_generated {S : Mixing.System G (X × Bool)}
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G) (F : X → Set X)
    (hfin : ∀ x, (F x).Finite)
    (hhit : ∀ A : Set (X × Bool), ∀ hA : MeasurableSet A,
      ∀ᵐ z ∂S.measure, 0 < S.eventLimit p hA z ↔ ∃ y ∈ twoSheetRow F z, y ∈ A) :
    S.IsSupportGenerated (freeUltrafilters G) := by
  let τ : X × Bool → X × Bool := fun z ↦ (z.1, !z.2)
  have hτ : Measurable τ := measurable_fst.prodMk
    ((measurable_of_countable (fun b : Bool ↦ !b)).comp measurable_snd)
  have hi : Function.Involutive τ := fun z ↦ by simp [τ]
  refine support_generated_of_unique_unpaired τ hτ hi hp _ ?_ hhit
  apply Eventually.of_forall
  intro z
  refine ⟨?_, Or.inl rfl, ?_, ?_⟩
  · apply (((hfin z.1).prod (finite_univ : (univ : Set Bool).Finite)).insert z).subset
    rintro y (rfl | ⟨hy,_⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨hy,mem_univ _⟩
  · rcases z with ⟨x,v⟩
    cases v <;> simp [twoSheetRow, τ]
  · intro y hy he
    exact Or.inr (Or.resolve_left hy he)

end LightMixing
end

/-! ## LightMixing.DegreeEvenOdd -/

/-! # The kernel of the binary extension from its even and odd limits -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X ι : Type*} [Fintype ι]

def sheetEven (A : Set (X × Bool)) (x : X) : ℝ :=
  (A.indicator (fun _ ↦ (1 : ℝ)) (x,false) + A.indicator (fun _ ↦ (1 : ℝ)) (x,true)) / 2

def sheetOdd (A : Set (X × Bool)) (z : X × Bool) : ℝ :=
  A.indicator (fun _ ↦ (1 : ℝ)) z - sheetEven A z.1

def rowDiagonal (w : ι → ℝ) (R : ι → X → X) (x : X) : ℝ :=
  ∑ i, if R i x = x then w i else 0

def sheetTransition (R : ι → X → X) (i : ι) (A : Set (X × Bool)) (z : X × Bool) : ℝ :=
  if R i z.1 = z.1 then A.indicator (fun _ ↦ (1 : ℝ)) z else sheetEven A (R i z.1)

/-- The odd part contributes precisely at diagonal atoms, replacing the
uniform average there by evaluation on the original sheet. -/
theorem sheetResponse (w : ι → ℝ) (R : ι → X → X) (A : Set (X × Bool)) (z : X × Bool) :
    (∑ i, w i * sheetEven A (R i z.1)) + rowDiagonal w R z.1 * sheetOdd A z =
    ∑ i, w i * sheetTransition R i A z := by
  rw [rowDiagonal, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : R i z.1 = z.1
  · simp only [sheetTransition, h, ite_true, sheetOdd]
    ring
  · simp [sheetTransition, h]

omit [Fintype ι] in
theorem sheetTransition_nonneg (R : ι → X → X) (i : ι)
    (A : Set (X × Bool)) (z : X × Bool) : 0 ≤ sheetTransition R i A z := by
  have hp (v : X × Bool) : 0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) v :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v
  unfold sheetTransition sheetEven
  split
  · exact hp _
  · exact div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num)

theorem sheetEven_pos (A : Set (X × Bool)) (x : X) :
    0 < sheetEven A x ↔ ∃ b, (x,b) ∈ A := by
  by_cases hf : (x,false) ∈ A <;> by_cases ht : (x,true) ∈ A <;>
    norm_num [sheetEven, Set.indicator, hf, ht, Bool.exists_bool]

theorem sheetResponse_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) (R : ι → X → X)
    (hdiag : ∀ x, ∃ i, R i x = x) (A : Set (X × Bool)) (z : X × Bool) :
    0 < (∑ i, w i * sheetEven A (R i z.1)) + rowDiagonal w R z.1 * sheetOdd A z ↔
    ∃ y ∈ twoSheetRow (fun x ↦ range fun i ↦ R i x) z, y ∈ A := by
  rw [sheetResponse]
  have hnn (i : ι) (_ : i ∈ Finset.univ) :
      0 ≤ w i * sheetTransition R i A z :=
    mul_nonneg (hw i).le (sheetTransition_nonneg _ _ _ _)
  rw [Finset.sum_pos_iff_of_nonneg hnn]
  constructor
  · rintro ⟨i,_,hi⟩
    have h := pos_of_mul_pos_right hi (hw i).le
    unfold sheetTransition at h
    split at h
    · refine ⟨z,Or.inl rfl,?_⟩
      by_contra hz
      simp [hz] at h
    · rename_i he
      obtain ⟨v,hv⟩ := (sheetEven_pos _ _).mp h
      exact ⟨(R i z.1,v),Or.inr ⟨⟨i,rfl⟩,he⟩,hv⟩
  · rintro ⟨⟨x,v⟩,he,hv⟩
    rcases he with he | ⟨⟨i,hi⟩,hne⟩
    · obtain ⟨i,hi⟩ := hdiag z.1
      rw [he] at hv
      exact ⟨i,Finset.mem_univ _,by simpa [sheetTransition,hi,hv] using hw i⟩
    · change R i z.1 = x at hi
      change x ≠ z.1 at hne
      refine ⟨i,Finset.mem_univ _,mul_pos (hw i) ?_⟩
      rw [sheetTransition, hi, ite_eq_right hne]
      exact (sheetEven_pos _ _).mpr ⟨v,hv⟩

variable [MeasurableSpace X]

/-- The diagonal weight in the difference kernel is at least the sum of squares. -/
theorem differenceKernel_diagonal (w : ι → ℝ) (hw : ∀ i, 0 < w i) (S : ι → X ≃ᵐ X)
    (x : X) :
    (∑ i, w i ^ 2) ≤ rowDiagonal (fun ij : ι × ι ↦ w ij.1 * w ij.2)
      (fun ij z ↦ S ij.2 ((S ij.1).symm z)) x := by
  rw [rowDiagonal, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  refine le_trans (b := if S i ((S i).symm x) = x then w i * w i else 0) ?_ ?_
  · simp [sq]
  · apply Finset.single_le_sum (f := fun j ↦
      if S j ((S i).symm x) = x then w i * w j else 0) _ (Finset.mem_univ i)
    intro j _
    split
    · exact (mul_pos (hw i) (hw j)).le
    · exact le_rfl

/-- Conclusion of the two-sheet argument once the even and odd weak limits hold. -/
theorem twoSheet_generated_of_even_odd [CommGroup G] [StandardBorelSpace X] [Nonempty ι]
    {T : Mixing.System G (X × Bool)} {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (S : ι → X ≃ᵐ X)
    (hlim : ∀ A : Set (X × Bool), ∀ hA : MeasurableSet A,
      ∀ᵐ z ∂T.measure, T.eventLimit p hA z =
        (∑ i, ∑ j, (w i * w j) * sheetEven A (S j ((S i).symm z.1))) +
          rowDiagonal (fun ij : ι × ι ↦ w ij.1 * w ij.2)
            (fun ij y ↦ S ij.2 ((S ij.1).symm y)) z.1 * sheetOdd A z) :
    T.IsSupportGenerated (freeUltrafilters G) := by
  let R : ι × ι → X → X := fun ij y ↦ S ij.2 ((S ij.1).symm y)
  let W : ι × ι → ℝ := fun ij ↦ w ij.1 * w ij.2
  have hW (ij : ι × ι) : 0 < W ij := mul_pos (hw _) (hw _)
  have hd (x : X) : ∃ ij, R ij x = x := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨(i,i),(S i).apply_symm_apply x⟩
  apply twoSheet_generated hp (fun x ↦ range fun ij ↦ R ij x) (fun _ ↦ finite_range _)
  intro A hA
  filter_upwards [hlim A hA] with z hz
  rw [hz, ← sheetResponse_pos hW R hd A z, Fintype.sum_prod_type]

end LightMixing
end
end

/-! ## LightMixing.ExamplesQuarter -/

/-! # The four automorphisms and the diagonal mass of the middle system -/

section
noncomputable section

namespace LightMixing

open Mixing MeasureTheory Filter Set
open scoped Topology Classical

/-- When no two entries in a row coincide, the diagonal weight of the
difference kernel equals the sum of squared weights. -/
theorem rowDiagonal_exact {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (w : ι → ℝ) (R : ι → X ≃ᵐ X)
    (hR : ∀ i, MeasurePreserving (R i) μ μ)
    (hd : ∀ᵐ x ∂μ, Function.Injective (fun i ↦ R i x)) :
    ∀ᵐ x ∂μ, rowDiagonal (fun ij : ι × ι ↦ w ij.1 * w ij.2)
      (fun ij z ↦ R ij.2 ((R ij.1).symm z)) x = ∑ i, w i ^ 2 := by
  have hu (i : ι) : ∀ᵐ x ∂μ, Function.Injective (fun j ↦ R j ((R i).symm x)) :=
    ((hR i).symm (R i)).quasiMeasurePreserving.ae hd
  filter_upwards [ae_all_iff.mpr hu] with x hx
  rw [rowDiagonal,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have he (j : ι) : R j ((R i).symm x) = x ↔ j = i := by
    constructor
    · intro h
      exact hx i (h.trans ((R i).apply_symm_apply x).symm)
    · rintro rfl
      exact (R j).apply_symm_apply x
  simp [he,sq]

namespace BinaryData

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
    {S : Mixing.System G (X × Bool)} {T : Mixing.System G X}
    (D : BinaryData S T)

def flipEquiv : (X × Bool) ≃ᵐ (X × Bool) where
  toFun := D.flip.toFun
  invFun := D.flip.toFun
  left_inv z := by simp [D.swap]
  right_inv z := by simp [D.swap]
  measurable_toFun := D.flip.preserves.measurable
  measurable_invFun := D.flip.preserves.measurable

def stepEquiv (S : Mixing.System G (X × Bool)) (a : G) : (X × Bool) ≃ᵐ (X × Bool) where
  toFun := S.act a
  invFun := S.act a⁻¹
  left_inv z := by
    change (S.act a⁻¹ ∘ S.act a) z = z
    rw [← S.act_mul,inv_mul_cancel,S.act_one]; rfl
  right_inv z := by
    change (S.act a ∘ S.act a⁻¹) z = z
    rw [← S.act_mul,mul_inv_cancel,S.act_one]; rfl
  measurable_toFun := (S.preserves _).measurable
  measurable_invFun := (S.preserves _).measurable

def quarter (a : G) : Bool × Bool → (X × Bool) ≃ᵐ (X × Bool)
  | (false,false) => MeasurableEquiv.refl _
  | (false,true) => D.flipEquiv
  | (true,false) => stepEquiv S a
  | (true,true) => (stepEquiv S a).trans D.flipEquiv

theorem quarter_preserves (a : G) (i : Bool × Bool) :
    MeasurePreserving (D.quarter a i) S.measure S.measure := by
  rcases i with ⟨_ | _,_ | _⟩
  · exact MeasurePreserving.id _
  · exact D.flip.preserves
  · exact S.preserves a
  · exact D.flip.preserves.comp (S.preserves a)

theorem quarter_rectangles (h : D.OddMixing) {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (a : G) (hbase : ∀ u, ultrafilterOperator T.koopmanRep p u =
      (1/2:ℝ) • (u + T.koopmanRep a u)) :
    FiniteRectangleLimit S p (fun _ : Bool × Bool ↦ 1/4)
      (fun i ↦ D.quarter a i) := by
  apply finiteRectangleLimit_of_operator S p _ _ (D.quarter_preserves a)
  intro v
  rw [D.quarter_limit h hp a hbase, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, map_add,smul_add]
  have hc : Lp.compMeasurePreserving (D.quarter a (true,true))
      (D.quarter_preserves a (true,true)) v =
      S.koopmanRep a (D.flip.pullback v) := by
    change Lp.compMeasurePreserving _ (D.flip.preserves.comp (S.preserves a)) v = _
    rw [Lp.compMeasurePreserving_comp_apply]
    rfl
  have he : Lp.compMeasurePreserving (D.quarter a (false,false))
      (D.quarter_preserves a (false,false)) v = v := Lp.compMeasurePreserving_id_apply v
  rw [hc,he]
  change _ = ((1/4:ℝ) • S.koopmanRep a (D.flip.pullback v) +
    (1/4:ℝ) • S.koopmanRep a v) + ((1/4:ℝ) • D.flip.pullback v + (1/4:ℝ) • v)
  abel

theorem quarter_distinct (a : G) (ha : ∀ᵐ x ∂T.measure, T.act a x ≠ x) :
    ∀ᵐ z ∂S.measure, Function.Injective (fun i ↦ D.quarter a i z) := by
  filter_upwards [D.base.preserves.quasiMeasurePreserving.ae ha] with z hz
  have hs : (S.act a z).1 ≠ z.1 := by
    have h := congrFun (D.base.equivariant a) z
    rw [Function.comp_apply,Function.comp_apply] at h
    rw [← h,D.proj] at hz
    exact hz
  let r := D.flip.toFun
  have hr (u : X × Bool) : (r u).1 = u.1 := by simp [r,D.swap]
  have hn (u : X × Bool) : r u ≠ u := by
    rcases u with ⟨x,b⟩
    cases b <;> simp [r,D.swap]
  have hs' : (r (S.act a z)).1 ≠ z.1 := by rwa [hr]
  have ht : (S.act a z).1 ≠ (r z).1 := by rwa [hr]
  have ht' : (r (S.act a z)).1 ≠ (r z).1 := by rwa [hr]
  rintro ⟨_ | _,_ | _⟩ ⟨_ | _,_ | _⟩ he
  · rfl
  · exact (hn _ he.symm).elim
  · exact (hs (congrArg Prod.fst he.symm)).elim
  · exact (hs' (congrArg Prod.fst he.symm)).elim
  · exact (hn _ he).elim
  · rfl
  · exact (ht (congrArg Prod.fst he.symm)).elim
  · exact (ht' (congrArg Prod.fst he.symm)).elim
  · exact (hs (congrArg Prod.fst he)).elim
  · exact (ht (congrArg Prod.fst he)).elim
  · rfl
  · exact (hn _ he.symm).elim
  · exact (hs' (congrArg Prod.fst he)).elim
  · exact (ht' (congrArg Prod.fst he)).elim
  · exact (hn _ he).elim
  · rfl

theorem quarter_diagonal (a : G) (ha : ∀ᵐ x ∂T.measure, T.act a x ≠ x) :
    ∀ᵐ z ∂S.measure, rowDiagonal (fun _ : (Bool × Bool) × (Bool × Bool) ↦ (1/4)*(1/4))
      (fun ij y ↦ D.quarter a ij.2 ((D.quarter a ij.1).symm y)) z = 1/4 := by
  have h := rowDiagonal_exact _ (fun _ ↦ 1/4) _ (D.quarter_preserves a) (D.quarter_distinct a ha)
  norm_num [Fintype.card_prod] at h ⊢
  exact h

end BinaryData
end LightMixing
end
end

/-! ## LightMixing.QuarterDiagonal -/

/-! # Diagonal rectangles when the summands are pointwise distinct -/

section
noncomputable section
open MeasureTheory Set Filter Mixing
open scoped Topology Classical
namespace LightMixing
variable {G X ι : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ]

theorem differenceGraph_exact [Fintype ι] (w : ι → ℝ) (R : ι → X ≃ᵐ X)
    (hw : ∀ i, 0 < w i) (hr : ∀ i, MeasurePreserving (R i) μ μ)
    (hd : ∀ᵐ x ∂μ, Function.Injective (fun i ↦ R i x))
    {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    diagonalRectangle (differenceGraph μ w R) A B = (∑ i, w i ^ 2) * μ.real (A ∩ B) := by
  rw [diagonalRectangle,differenceGraph_real hw ((ha.prod hb).inter
    (measurableSet_eq_fun measurable_fst measurable_snd)), Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · have he : (fun x ↦ (R i x,R i x)) ⁻¹' (A ×ˢ B ∩ {z | z.1 = z.2}) = R i ⁻¹' (A ∩ B) := by
      ext x
      simp
    rw [he,(hr i).measureReal_preimage (ha.inter hb).nullMeasurableSet,sq]
  · intro j _ hne
    have hz : μ ((fun x ↦ (R i x,R j x)) ⁻¹' (A ×ˢ B ∩ {z | z.1 = z.2})) = 0 := by
      apply ae_eq_empty.mp
      filter_upwards [hd] with x hx
      exact propext ⟨fun h ↦ (hne (hx (Eq.symm h.2))).elim,fun h ↦ h.elim⟩
    rw [measureReal_def,hz,ENNReal.toReal_zero,mul_zero]
  · simp

end LightMixing
end
end

/-! ## LightMixing.OddQuarter -/

/-! # The one-quarter limit on the last odd subspace -/

section
noncomputable section
open MeasureTheory Set Filter Mixing
open scoped Topology Classical
namespace LightMixing.SignCocycle
variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
  {c : SignCocycle T} {p : Ultrafilter G} {q : Measure (X × X)}

theorem SheetLimit.weighted_rect (h : c.SheetLimit p q)
    {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Tendsto (fun g ↦ ∫ x in A ∩ T.act g ⁻¹' B, c.val g x ∂T.measure)
      (p : Filter G) (𝓝 (diagonalRectangle q A B)) := by
  have ht (v : Bool) := c.system.tendsto_eventLimit p
    (ha.prod (measurableSet_singleton false)) (hb.prod (measurableSet_singleton v))
  have hl := ((ht false).sub (ht true)).const_mul (2:ℝ)
  rw [h _ _ _ _ ha hb,h _ _ _ _ ha hb] at hl
  norm_num [c.sheet_correlation _ ha hb] at hl
  convert hl using 1
  · funext g
    ring
  · congr 1
    ring

theorem SheetLimit.weighted_quarter (h : c.SheetLimit p q)
    (hd : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      diagonalRectangle q A B = (1/4:ℝ) * T.measure.real (A ∩ B)) :
    Tendsto (fun g ↦ ContinuousLinearMapWOT.ofCLM (c.weighted g)) (p : Filter G)
      (𝓝 (ContinuousLinearMapWOT.ofCLM ((1/4:ℂ) •
        ContinuousLinearMap.id ℂ (Lp ℂ 2 T.measure)))) := by
  apply wot_of_event_coefficients T c.weighted_bound
  intro A B ha hb
  have he (g : G) := weightedComposition_coefficient (T.preserves g)
    (U := c.weighted g) (c.weighted_apply g) ha hb
  simp_rw [he]
  rw [smul_apply,ContinuousLinearMap.id_apply,inner_smul_right,eventVector,eventVector,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  have ht := (Complex.continuous_ofReal.tendsto _).comp (h.weighted_rect ha hb)
  simpa [Function.comp_def,hd A B ha hb] using ht

theorem SheetLimit.odd_quarter (h : c.SheetLimit p q)
    (hd : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      diagonalRectangle q A B = (1/4:ℝ) * T.measure.real (A ∩ B))
    (v : Lp ℂ 2 c.system.measure) (hv : c.binary.flip.pullback v = -v) :
    ultrafilterOperator c.system.koopmanRep p v = (1/4:ℂ) • v := by
  obtain ⟨f,rfl⟩ := c.oddLift_range v hv
  apply ext_inner_left ℂ
  intro w
  have hlim := tendsto_ultrafilterOperator_coeff c.system.koopmanRep p w (c.oddLift f)
  simp_rw [c.oddLift_weighted] at hlim
  let d := (InnerProductSpace.toDual ℂ _ w).comp c.oddLift
  have ht := ((ContinuousLinearMapWOT.continuous_dual_apply f d).tendsto _).comp
    (h.weighted_quarter hd)
  rw [← map_smul]
  exact tendsto_nhds_unique hlim ht

end LightMixing.SignCocycle
end
end

/-! ## LightMixing.LimitOperator -/

/-! # Limit couplings and the Koopman limit on the whole Hilbert space -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Mixing.System.LimitCoupling
variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {S : System G X}
  {p : Ultrafilter G} {q : Measure (X × X)} (h : S.LimitCoupling p q)
include h

theorem operator_eq :
    h.joining.fstFactor.pullback.toContinuousLinearMap.adjoint.comp
      h.joining.sndFactor.pullback.toContinuousLinearMap = ultrafilterOperator S.koopmanRep p := by
  have := h.joining.probability
  apply sub_eq_zero.mp
  apply zero_of_event_coefficients S
  intro A B ha hb
  rw [sub_apply,inner_sub_right,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  apply sub_eq_zero.mpr
  change inner ℂ (Lp.compMeasurePreserving Prod.fst h.joining.fst (eventVector S ha))
    (Lp.compMeasurePreserving Prod.snd h.joining.snd (eventVector S hb)) = _
  rw [eventVector,eventVector,Lp.indicatorConstLp_compMeasurePreserving,
    Lp.indicatorConstLp_compMeasurePreserving,L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  have ht := tendsto_ultrafilterOperator_coeff S.koopmanRep p (eventVector S ha) (eventVector S hb)
  simp only [koopman_event_coeff] at ht
  exact tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp (h.real_limit ha hb)) ht

theorem inner_eq (v w : Lp ℂ 2 S.measure) :
    inner ℂ (h.joining.fstFactor.pullback v) (h.joining.sndFactor.pullback w) =
      inner ℂ v (ultrafilterOperator S.koopmanRep p w) := by
  rw [← h.operator_eq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem fixed_diagonal {v : Lp ℂ 2 S.measure}
    (hv : ultrafilterOperator S.koopmanRep p v = v) :
    ∀ᵐ z ∂q, v z.1 = v z.2 := by
  let a := h.joining.fstFactor.pullback
  let b := h.joining.sndFactor.pullback
  have he : a v = b v := by
    have hi := h.inner_eq v v
    rw [hv] at hi
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [inner_sub_left,inner_sub_right,inner_sub_right,a.inner_map_map,b.inner_map_map]
    have h' : inner ℂ (b v) (a v) = inner ℂ v v := by
      rw [← inner_conj_symm,show inner ℂ (a v) (b v) = _ from hi,inner_conj_symm]
    rw [h',show inner ℂ (a v) (b v) = _ from hi,sub_self]
  have ha : (a v : X × X → ℂ) =ᵐ[q] v ∘ Prod.fst := Lp.coeFn_compMeasurePreserving _ h.joining.fst
  have hb : (b v : X × X → ℂ) =ᵐ[q] v ∘ Prod.snd := Lp.coeFn_compMeasurePreserving _ h.joining.snd
  rw [he] at ha
  exact ha.symm.trans hb

end Mixing.System.LimitCoupling
end
end

/-! ## LightMixing.OddProduct -/

/-! # Products of two rigid odd observables over a mildly mixing base -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical
namespace LightMixing
variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
  {S : Mixing.System G Y} {T : Mixing.System G X}
  {p : Ultrafilter G} {q : Measure (Y × Y)}

theorem base_product [Countable G] (F : FactorMap S T)
    (hm : IsMildlyMixing T.koopmanZeroRep) (hp : p ∈ freeIdempotentUltrafilters G)
    (h : S.LimitCoupling p q) :
    q.map (Prod.map F.toFun F.toFun) = T.measure.prod T.measure := by
  have ht : T.IsUMixing (freeIdempotentUltrafilters G) :=
    (isMildlyMixing_iff_isUMixing_freeIdempotents _).mp hm
  have := h.joining.probability
  apply Measure.ext_prod
  intro A B ha hb
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.prod_prod,ENNReal.toReal_mul]
  exact tendsto_nhds_unique ((h.factor F).real_limit ha hb)
    ((T.isUMixing_iff_events _).mp ht p hp _ _ ha hb)

theorem constant_on_base [Countable G] (F : FactorMap S T)
    (hm : IsMildlyMixing T.koopmanZeroRep) (hp : p ∈ freeIdempotentUltrafilters G)
    (h : S.LimitCoupling p q) {f : X → ℂ} (hf : Measurable f)
    (he : ∀ᵐ z ∂q, f (F.toFun z.1) = f (F.toFun z.2)) :
    ∃ a : ℂ, ∀ᵐ x ∂T.measure, f x = a := by
  have hh : ∀ᵐ z ∂T.measure.prod T.measure, f z.1 = f z.2 := by
    rw [← base_product F hm hp h]
    exact (ae_map_iff (μ := q)
      (F.preserves.measurable.prodMap F.preserves.measurable).aemeasurable
      (measurableSet_eq_fun (hf.comp measurable_fst) (hf.comp measurable_snd))).mpr he
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod hh).exists
  exact ⟨f x, hx.mono fun _ h' ↦ h'.symm⟩

namespace SignCocycle
variable (c : SignCocycle T)

theorem odd_formula {v : Lp ℂ 2 c.system.measure} (hv : c.binary.flip.pullback v = -v) :
    ∀ᵐ z ∂c.system.measure, v z = (parity z : ℂ) * v (z.1,false) := by
  have ht : (c.binary.flip.pullback v : X × Bool → ℂ) =ᵐ[c.system.measure]
      v ∘ c.binary.flip.toFun := Lp.coeFn_compMeasurePreserving _ c.binary.flip.preserves
  rw [hv] at ht
  filter_upwards [ht.symm.trans (Lp.coeFn_neg _)] with z hz
  change v (z.1,!z.2) = -v z at hz
  rcases z with ⟨x,_|_⟩ <;> simp [parity] at hz ⊢
  rw [hz,neg_neg]

theorem odd_product_constant [Countable G] [StandardBorelSpace X]
    (hm : IsMildlyMixing T.koopmanZeroRep) (hp : p ∈ freeIdempotentUltrafilters G)
    {v w : Lp ℂ 2 c.system.measure} (hv : c.binary.flip.pullback v = -v)
    (hw : c.binary.flip.pullback w = -w)
    (hv' : ultrafilterOperator c.system.koopmanRep p v = v)
    (hw' : ultrafilterOperator c.system.koopmanRep p w = w) :
    ∃ a : ℂ, ∀ᵐ z ∂c.system.measure, v z * w z = a := by
  obtain ⟨r,hr⟩ := c.system.exists_limitCoupling p
  let f (x : X) := v (x,false) * w (x,false)
  have hf : Measurable f := ((Lp.stronglyMeasurable v).measurable.comp measurable_prodMk_right).mul
    ((Lp.stronglyMeasurable w).measurable.comp measurable_prodMk_right)
  have he : ∀ᵐ z ∂c.system.measure, v z * w z = f z.1 := by
    filter_upwards [c.odd_formula hv,c.odd_formula hw] with z hz hy
    rw [hz,hy,mul_mul_mul_comm,← Complex.ofReal_mul,sign_square (parity_abs z),
      Complex.ofReal_one,one_mul]
  have hh : ∀ᵐ z ∂r, f (c.projection.toFun z.1) = f (c.projection.toFun z.2) := by
    filter_upwards [hr.joining.fst.quasiMeasurePreserving.ae he,
      hr.joining.snd.quasiMeasurePreserving.ae he,hr.fixed_diagonal hv',hr.fixed_diagonal hw']
      with z hx hy hv'' hw''
    exact hx.symm.trans ((congrArg₂ (· * ·) hv'' hw'').trans hy)
  obtain ⟨a,ha⟩ := constant_on_base c.projection hm hp hr hf hh
  refine ⟨a,?_⟩
  filter_upwards [c.projection.preserves.quasiMeasurePreserving.ae ha,he] with x hx hy
    using hy.trans hx

end SignCocycle
end LightMixing
end
end

/-! ## LightMixing.OddRigid -/

/-! # Rigidity on a binary extension forces an odd eigenvector -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology
namespace LightMixing.SignCocycle
variable {G X : Type*} [CommGroup G] [Countable G] [MeasurableSpace X]
  {T : Mixing.System G X} {p : Ultrafilter G} (c : SignCocycle T)

theorem fixed_odd (hm : IsMildlyMixing T.koopmanZeroRep) (hp : p ∈ freeIdempotentUltrafilters G)
    {v : Lp ℂ 2 c.system.measure} (hz : v ∈ meanZero c.system.measure)
    (hv : ultrafilterOperator c.system.koopmanRep p v = v) :
    c.binary.flip.pullback v = -v := by
  let D := c.binary
  obtain ⟨u,hu⟩ := D.even_pullback v
  have hu₀ : u ∈ meanZero T.measure := by
    rw [meanZero,Submodule.mem_orthogonal_singleton_iff_inner_right,
      ← D.base.pullback.inner_map_map,D.base.pullback_one,hu,inner_add_right]
    have h₁ : inner ℂ (constantOne c.system.measure) v = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz
    rw [h₁,zero_add,← D.flip.pullback_one,D.flip.pullback.inner_map_map,h₁]
  have hT : Intertwines T.koopmanZeroRep T.koopmanRep (meanZero T.measure).subtypeL :=
    fun _ _ ↦ rfl
  have he : ultrafilterOperator T.koopmanRep p u = 0 := by
    have hh := (hT.ultrafilter p ⟨u,hu₀⟩).symm
    rw [(isMildlyMixing_iff_isUMixing_freeIdempotents _).mp hm p hp,zero_apply,map_zero] at hh
    exact hh
  have ha := D.base.intertwines_pullback.ultrafilter p u
  change D.base.pullback (ultrafilterOperator T.koopmanRep p u) =
    ultrafilterOperator c.system.koopmanRep p (D.base.pullback u) at ha
  have hh : D.flip.pullback (ultrafilterOperator c.system.koopmanRep p v) =
      ultrafilterOperator c.system.koopmanRep p (D.flip.pullback v) :=
    D.flip.intertwines_pullback.ultrafilter p v
  rw [he,map_zero,hu,map_add,← hh,hv] at ha
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans ha.symm)

theorem fixed_eigen [StandardBorelSpace X] (hm : IsMildlyMixing T.koopmanZeroRep)
    (hp : p ∈ freeIdempotentUltrafilters G)
    {v : Lp ℂ 2 c.system.measure} (hne : v ≠ 0) (hz : v ∈ meanZero c.system.measure)
    (hv : ultrafilterOperator c.system.koopmanRep p v = v) (g : G) :
    ∃ b : ℂ, c.system.koopmanRep g v = b • v := by
  have ho := c.fixed_odd hm hp hz hv
  obtain ⟨a,ha⟩ := c.odd_product_constant hm hp ho ho hv hv
  have h0 : a ≠ 0 := by
    rintro rfl
    apply hne
    apply Lp.ext
    filter_upwards [ha,Lp.coeFn_zero ℂ 2 c.system.measure] with x hx hy
    rw [hy]
    exact mul_self_eq_zero.mp hx
  let w := c.system.koopmanRep g v
  have hw : c.binary.flip.pullback w = -w := by
    unfold w
    rw [c.binary.flip.pullback_koopman,ho,map_neg]
  have hw' : ultrafilterOperator c.system.koopmanRep p w = w := by
    unfold w
    rw [← ultrafilterOperator_commute,hv]
  obtain ⟨b,hb⟩ := c.odd_product_constant hm hp ho hw hv hw'
  refine ⟨b/a,?_⟩
  apply Lp.ext
  filter_upwards [ha,hb,Lp.coeFn_smul (b/a) v] with x hx hy h
  rw [h,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff h0,← hx,← hy]
  change w x * (v x * v x) = _
  ring

theorem mild_of_quarter [StandardBorelSpace X] (hm : IsMildlyMixing T.koopmanZeroRep)
    (q : Ultrafilter G)
    (hq : ∀ v : Lp ℂ 2 c.system.measure, c.binary.flip.pullback v = -v →
      ultrafilterOperator c.system.koopmanRep q v = (1/4:ℂ) • v) :
    IsMildlyMixing c.system.koopmanZeroRep := by
  rintro v ⟨g,hg,hv⟩
  obtain ⟨p,hp,h⟩ := exists_freeIdempotent_fixed_of_rigidAlong c.system.koopmanZeroRep g hg v hv
  let u := (v : Lp ℂ 2 c.system.measure)
  have hS : Intertwines c.system.koopmanZeroRep c.system.koopmanRep
      (meanZero c.system.measure).subtypeL := fun _ _ ↦ rfl
  have hu : ultrafilterOperator c.system.koopmanRep p u = u := by
    have he := hS.ultrafilter p v
    rw [h] at he
    exact he.symm
  apply Subtype.ext
  change u = 0
  by_contra hn
  have hu' : ‖inner ℂ u u‖ = ‖u‖ ^ 2 := by
    rw [← inner_self_re_eq_norm,inner_self_eq_norm_sq]
  have hs (k : G) : ‖inner ℂ u (c.system.koopmanRep k u)‖ = ‖u‖ ^ 2 := by
    obtain ⟨b,hb⟩ := c.fixed_eigen hm hp hn v.property hu k
    have he : ‖b‖ = 1 := by
      have hl := congrArg norm hb
      rw [LinearIsometryEquiv.norm_map,norm_smul] at hl
      exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hn)) (hl.symm.trans (one_mul _).symm)
    rw [hb,inner_smul_right,norm_mul,he,one_mul,hu']
  have ht := (tendsto_ultrafilterOperator_coeff c.system.koopmanRep q u u).norm
  simp_rw [hs,hq u (c.fixed_odd hm hp v.property hu),inner_smul_right,norm_mul,
    hu'] at ht
  have he := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at he
  nlinarith [norm_pos_iff.mpr hn]

end LightMixing.SignCocycle
end
end

/-! ## LightMixing.Proper -/

/-! # The two successive extensions in Theorem 5.2 -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical
namespace LightMixing
variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
  {T : Mixing.System G X}

theorem SignCocycle.free_above (c : SignCocycle T)
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x) :
    ∀ᵐ x ∂c.system.measure, ∀ g : G, g ≠ 1 → c.system.act g x ≠ x := by
  filter_upwards [c.projection.preserves.quasiMeasurePreserving.ae hfree] with x hx
  exact fun g hg he ↦ hx g hg (congrArg Prod.fst he)

variable [Countable G] [Infinite G] [StandardBorelSpace X]

theorem proper_extensions
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (hm : IsMildlyMixing T.koopmanZeroRep)
    (hg : T.IsSupportGenerated (freeUltrafilters G))
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    {a : G} (ha : a ≠ 1)
    (hbase : ∀ v, ultrafilterOperator T.koopmanRep p v = (1/2:ℝ) • (v + T.koopmanRep a v)) :
    ∃ (c : SignCocycle T) (d : SignCocycle c.system),
      c.binary.OddMixing ∧ IsMildlyMixing c.system.koopmanZeroRep ∧
      IsMildlyMixing d.system.koopmanZeroRep ∧
      d.system.IsSupportGenerated (freeUltrafilters G) ∧
      c.system.InSupportClosure (freeUltrafilters G) ∧
      ¬ c.system.IsSupportGenerated (freeUltrafilters G) ∧
      (∀ A, MeasurableSet A → (MeasurableSet[c.system.supportSigma (freeUltrafilters G)] A ↔
        ∃ B : Set X, MeasurableSet B ∧ A =ᵐ[c.system.measure] Prod.fst ⁻¹' B)) ∧
      FiniteRectangleLimit c.system p (fun _ : Bool × Bool ↦ 1/4)
        (fun i ↦ c.binary.quarter a i) ∧
      (∃ q ∈ freeUltrafilters G, ∀ v : Lp ℂ 2 d.system.measure,
        d.binary.flip.pullback v = -v → ultrafilterOperator d.system.koopmanRep q v =
          (1/4:ℂ) • v) := by
  obtain ⟨c,hc⟩ := SignCocycle.exists_odd_mixing hfree
  have hmc := c.binary.mild hc hm
  have hlim := c.binary.quarter_rectangles hc hp a hbase
  have hw (_ : Bool × Bool) : (0:ℝ) < 1/4 := by norm_num
  have hr := c.binary.quarter_preserves a
  obtain ⟨t,ht,hav,htg⟩ := hlim.graph_sequence hp hw hr
  obtain ⟨d,q,hq,hs⟩ := SignCocycle.exists_sheet_limit (c.free_above hfree) htg ht hav
  have hgen := hs.generated hq hw hr
  have hd := c.binary.quarter_distinct a (hfree.mono fun _ hx ↦ hx a ha)
  have hq' : ∀ v : Lp ℂ 2 d.system.measure, d.binary.flip.pullback v = -v →
      ultrafilterOperator d.system.koopmanRep q v = (1/4:ℂ) • v := by
    apply hs.odd_quarter
    intro A B hA hB
    rw [differenceGraph_exact _ _ hw hr hd hA hB]
    norm_num [Fintype.card_prod]
  exact ⟨c,d,hc,hmc,d.mild_of_quarter hmc q hq',hgen,
    d.projection.inSupportClosure (Mixing.System.inSupportClosure_of_generated hgen),
    c.binary.not_generated hc,fun _ hA ↦ c.binary.support_iff hc hg hA,hlim,q,hq,hq'⟩

end LightMixing
end
end

/-! ## LightMixing.ClassicalExtensions -/

/-! # A concrete pair of successive extensions of the classical Chacon transformation -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Classical
namespace LightMixing
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable

theorem classical_extensions :
    ∃ (c : SignCocycle chaconTowerSystem) (d : SignCocycle c.system),
      c.binary.OddMixing ∧ IsMildlyMixing c.system.koopmanZeroRep ∧
      IsMildlyMixing d.system.koopmanZeroRep ∧
      d.system.IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
      c.system.InSupportClosure (freeUltrafilters (Multiplicative ℤ)) ∧
      ¬ c.system.IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
      (∀ A, MeasurableSet A →
        (MeasurableSet[c.system.supportSigma (freeUltrafilters (Multiplicative ℤ))] A ↔
          ∃ B, MeasurableSet B ∧ A =ᵐ[c.system.measure] Prod.fst ⁻¹' B)) ∧
      (∃ p ∈ freeUltrafilters (Multiplicative ℤ),
        FiniteRectangleLimit c.system p (fun _ : Bool × Bool ↦ 1/4)
          (fun i ↦ c.binary.quarter (Multiplicative.ofAdd (-1)) i)) := by
  obtain ⟨p,hp,hl⟩ := chacon_free_polynomial
  have hf : ∀ᵐ x ∂chaconTowerSystem.measure, ∀ g, g ≠ 1 → chaconTowerSystem.act g x ≠ x := by
    filter_upwards [chacon_ae_free] with x hx
    exact fun g hg ↦ hx g.toAdd hg
  have hbase (v) : ultrafilterOperator chaconTowerSystem.koopmanRep p v =
      (1/2:ℝ) • (v + chaconTowerSystem.koopmanRep (Multiplicative.ofAdd (-1)) v) := by
    rw [hl,Finset.sum_pair (by norm_num : (0:ℤ) ≠ -1),smul_add]
    simp
  have hne : Multiplicative.ofAdd (-1:ℤ) ≠ 1 := by decide
  obtain ⟨c,d,hc,hmc,hmd,hg,hh,hn,hf',hq,_⟩ :=
    proper_extensions hf chacon_mild chacon_isSupportGenerated hp hne hbase
  exact ⟨c,d,hc,hmc,hmd,hg,hh,hn,hf',p,hp,hq⟩

end LightMixing
end
end

/-! ## LightMixing.ThreeCutTower -/

/-! # Rank-one tower data for the variable three-cut construction

A tower is recorded by its levels, listed from bottom to top. There are
three subcolumns of equal height with one intervening spacer, whose
position may depend on the stage. The exhaustion and approximation
conditions express the rank-one presentation on the probability space.
-/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff

namespace LightMixing.ThreeCut
abbrev Z := Multiplicative ℤ
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X}

def move (S : Mixing.System Z X) (n : ℕ) := S.act (Multiplicative.ofAdd (n : ℤ))

theorem move_zero (S : Mixing.System Z X) : move S 0 = id := by
  simpa [move] using S.act_one

theorem move_add (S : Mixing.System Z X) (m n : ℕ) (x : X) :
    move S (m+n) x = move S m (move S n x) := by
  unfold move
  rw [Nat.cast_add]
  exact congrFun (S.act_mul (Multiplicative.ofAdd (m:ℤ)) (Multiplicative.ofAdd (n:ℤ))) x

theorem move_preserves (S : Mixing.System Z X) (n : ℕ) :
    MeasurePreserving (move S n) S.measure S.measure := S.preserves _

def height : ℕ → ℕ
  | 0 => 1
  | n+1 => 3 * height n + 1

theorem height_succ (n : ℕ) : height (n+1) = 3 * height n + 1 := rfl

theorem height_gt (n : ℕ) : n < height n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [height_succ]; omega

theorem height_pos (n : ℕ) : 0 < height n := (Nat.zero_le n).trans_lt (height_gt n)

theorem height_mono : StrictMono height :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [height_succ]; omega

def tower (L : ℕ → ℕ → Set X) (n : ℕ) := ⋃ i : Fin (height n), L n i

def uniform (L : ℕ → ℕ → Set X) (n : ℕ) (A : Set X) :=
  ∀ i < height n, ∀ x ∈ L n i, ∀ y ∈ L n i, x ∈ A ↔ y ∈ A

structure Data (S : Mixing.System Z X) (code : ℕ → Bool) where
  L : ℕ → ℕ → Set X
  meas : ∀ n i, MeasurableSet (L n i)
  disjoint : ∀ n i j, i < height n → j < height n → i ≠ j → _root_.Disjoint (L n i) (L n j)
  shift : ∀ n i k, i+k < height n → move S k ⁻¹' L n (i+k) = L n i
  cut : ∀ n i, i < height n → L n i =
    L (n+1) i ∪ L (n+1) (height n + (if code n then 0 else 1) + i) ∪
      L (n+1) (2 * height n + 1 + i)
  exhaust : Tendsto (fun n ↦ S.measure.real (tower L n)ᶜ) atTop (𝓝 0)
  approximate : ∀ A : Set X, MeasurableSet A → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∃ E : Set X, MeasurableSet E ∧ uniform L n E ∧ S.measure.real (A ∆ E) < ε

variable {e : ℕ → Bool} (d : Data S e)
namespace Data

def offset (e : ℕ → Bool) (n : ℕ) := height n + (if e n then 0 else 1)

theorem offset_range (e : ℕ → Bool) (n : ℕ) :
    offset e n = height n ∨ offset e n = height n + 1 := by
  cases h : e n <;> simp [offset,h]

theorem tower_meas (n) : MeasurableSet (tower d.L n) :=
  MeasurableSet.iUnion fun _ ↦ d.meas _ _

theorem shifted {n i k : ℕ} (hi : i+k < height n) {x : X} (hx : x ∈ d.L n i) :
    move S k x ∈ d.L n (i+k) := by
  change x ∈ move S k ⁻¹' _
  rwa [d.shift _ _ _ hi]

theorem measure_level {n i : ℕ} (hi : i < height n) :
    S.measure.real (d.L n i) = S.measure.real (d.L n 0) := by
  have hh := d.shift n 0 i (by omega)
  rw [zero_add] at hh
  rw [← hh,(move_preserves S i).measureReal_preimage (d.meas _ _).nullMeasurableSet]

theorem mass (n : ℕ) :
    S.measure.real (tower d.L n) = (height n : ℝ) * S.measure.real (d.L n 0) := by
  rw [tower,measureReal_iUnion_fintype]
  · simp_rw [fun i : Fin (height n) ↦ d.measure_level i.isLt]
    simp
  · exact fun i j h ↦ d.disjoint n _ _ i.isLt j.isLt (mt Fin.ext h)
  · exact fun _ ↦ d.meas _ _

theorem mass_le (n : ℕ) : (height n : ℝ) * S.measure.real (d.L n 0) ≤ 1 := by
  rw [← d.mass]
  simp

theorem base_vanish : Tendsto (fun n ↦ S.measure.real (d.L n 0)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n ↦ measureReal_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ) + 1),mul_comm]
  have hn : (n:ℝ)+1 ≤ height n := by exact_mod_cast height_gt n
  exact (mul_le_mul_of_nonneg_right hn measureReal_nonneg).trans (d.mass_le n)

end Data
end LightMixing.ThreeCut
end
end

/-! ## LightMixing.ThreeCutNames -/

/-! # Comparing adjacent subcolumns with either position of the spacer -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff
namespace LightMixing.ThreeCut.Data
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
  (d : Data S e) {n i : ℕ} {x : X}

theorem first (hi : i < height n) : d.L (n+1) i ⊆ d.L n i := by
  rw [d.cut n i hi]
  exact fun _ h ↦ Or.inl (Or.inl h)

theorem nested {m : ℕ} (hi : i < height n) (hm : n ≤ m) : d.L m i ⊆ d.L n i := by
  induction m,hm using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k hk ih => exact (d.first (hi.trans_le (height_mono.monotone hk))).trans ih

theorem second (hi : i < height n) (hx : x ∈ d.L (n+1) i) :
    move S (offset e n) x ∈ d.L n i := by
  rw [d.cut n i hi]
  apply Or.inl
  apply Or.inr
  change _ ∈ d.L (n+1) (offset e n + i)
  rw [add_comm (offset e n) i]
  apply d.shifted _ hx
  rw [height_succ]
  have h := offset_range e n
  omega

theorem third (hi : i < height n) (hx : x ∈ d.L (n+1) i) :
    move S (2 * height n + 1) x ∈ d.L n i := by
  rw [d.cut n i hi]
  apply Or.inr
  rw [add_comm (2 * height n + 1) i]
  apply d.shifted _ hx
  rw [height_succ]
  omega

def OnLevel (E U : Set X) := ∀ x ∈ U, ∀ y ∈ U, x ∈ E ↔ y ∈ E

theorem pair_names {E : Set X} (hi : i+1 < height n) (hx : x ∈ d.L (n+1) i)
    (h₀ : OnLevel E (d.L n i)) (h₁ : OnLevel E (d.L n (i+1))) :
    ((move S (height n + 1) x ∈ E ↔ x ∈ E) ∧
     (move S (height n + 1 + offset e n) x ∈ E ↔ move S 1 x ∈ E)) ∨
    ((move S (height n + 1) x ∈ E ↔ move S 1 x ∈ E) ∧
     (move S (height n + 1 + offset e n) x ∈ E ↔ x ∈ E)) := by
  have hi' : i < height n := by omega
  have hy : move S 1 x ∈ d.L (n+1) (i+1) := d.shifted (by rw [height_succ]; omega) hx
  have h₂ := h₀ _ (d.second hi' hx) _ (d.first hi' hx)
  have h₃ := h₀ _ (d.third hi' hx) _ (d.first hi' hx)
  have h₂' := h₁ _ (d.second hi hy) _ (d.first hi hy)
  have h₃' := h₁ _ (d.third hi hy) _ (d.first hi hy)
  rw [← move_add] at h₂' h₃'
  rcases offset_range e n with h|h
  · right
    rw [h] at h₂' ⊢
    rw [show height n + 1 + height n = 2 * height n + 1 by omega]
    exact ⟨h₂',h₃⟩
  · left
    rw [h] at h₂ ⊢
    rw [show height n + 1 + (height n + 1) = 2 * height n + 1 + 1 by omega]
    exact ⟨h₂,h₃'⟩

theorem level_step_mass (n : ℕ) :
    S.measure.real (d.L n 0) = 3 * S.measure.real (d.L (n+1) 0) := by
  have h := offset_range e n
  have hh := height_pos n
  have hl (i j : ℕ) (hi : i < j) (hj : j < height (n+1)) :=
    d.disjoint (n+1) i j (hi.trans hj) hj hi.ne
  have he := d.cut n 0 hh
  rw [add_zero,add_zero] at he
  change _ = d.L (n+1) 0 ∪ d.L (n+1) (offset e n) ∪ d.L (n+1) (2 * height n + 1) at he
  have ht := height_succ n
  rw [he,measureReal_union (disjoint_union_left.mpr
    ⟨hl 0 (2*height n+1) (by omega) (by omega),hl (offset e n) (2*height n+1) (by omega) (by omega)⟩) (d.meas _ _),
    measureReal_union (hl 0 (offset e n) (by omega) (by omega)) (d.meas _ _),
    d.measure_level (n := n+1) (i := offset e n) (by omega),
    d.measure_level (n := n+1) (i := 2 * height n + 1) (by omega)]
  ring

end LightMixing.ThreeCut.Data
end
end

/-! ## LightMixing.ThreeCutStep -/

/-! # An exact recursion for the correlation on a level -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff
namespace LightMixing.ThreeCut.Data
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
  (d : Data S e) {n i : ℕ} {E : Set X}

theorem integral_level {f : X → ℝ} (hf : Measurable f)
    {k : ℕ} (hi : i+k < height n) :
    (∫ x in d.L n (i+k), f x ∂S.measure) =
      ∫ x in d.L n i, f (move S k x) ∂S.measure := by
  have h := setIntegral_map (d.meas n (i+k)) hf.aestronglyMeasurable
    (move_preserves S k).aemeasurable
  rw [(move_preserves S k).map_eq,d.shift _ _ _ hi] at h
  exact h

theorem integral_cut {f : X → ℝ} (hf : Measurable f) (hint : Integrable f S.measure)
    (hi : i < height n) :
    (∫ x in d.L n i, f x ∂S.measure) = ∫ x in d.L (n+1) i,
      (f x + f (move S (offset e n) x) + f (move S (2 * height n + 1) x)) ∂S.measure := by
  have h := offset_range e n
  have hh := height_succ n
  have hl (u v : ℕ) (hu : u < v) (hv : v < height (n+1)) :=
    d.disjoint (n+1) u v (hu.trans hv) hv hu.ne
  have he := d.cut n i hi
  change _ = d.L (n+1) i ∪ d.L (n+1) (offset e n + i) ∪
    d.L (n+1) (2 * height n + 1 + i) at he
  rw [add_comm (offset e n) i,add_comm (2 * height n + 1) i] at he
  have hA := hl i (i+offset e n) (by omega) (by omega)
  have hB := hl i (i+(2*height n+1)) (by omega) (by omega)
  have hC := hl (i+offset e n) (i+(2*height n+1)) (by omega) (by omega)
  have hfi (k : ℕ) : Integrable (fun x ↦ f (move S k x)) S.measure :=
    (move_preserves S k).integrable_comp_of_integrable hint
  have hs : Integrable (fun x ↦ f x + f (move S (offset e n) x)) S.measure := hint.add (hfi _)
  rw [he,setIntegral_union (disjoint_union_left.mpr ⟨hB,hC⟩) (d.meas _ _)
    hint.integrableOn hint.integrableOn,
    setIntegral_union hA (d.meas _ _) hint.integrableOn hint.integrableOn,
    d.integral_level hf (k := offset e n) (i := i) (n := n+1) (by omega),
    d.integral_level hf (k := 2*height n+1) (i := i) (n := n+1) (by omega),
    integral_add hs.integrableOn (hfi _).integrableOn,
    integral_add hint.integrableOn (hfi _).integrableOn]

def error (S : Mixing.System Z X) (n : ℕ) (E : Set X) (x : X) :=
  2 * E.indicator (1 : X → ℝ) (move S (height n+1) x) -
    E.indicator (1 : X → ℝ) x - E.indicator (1 : X → ℝ) (move S 1 x)

theorem error_meas (S : Mixing.System Z X) (n : ℕ) (he : MeasurableSet E) :
    Measurable (error S n E) := by
  have h : Measurable (E.indicator (1 : X → ℝ)) := measurable_const.indicator he
  exact ((measurable_const.mul (h.comp (move_preserves S _).measurable)).sub h).sub
    (h.comp (move_preserves S _).measurable)

theorem error_bound (S : Mixing.System Z X) (n : ℕ) (E : Set X) (x : X) :
    ‖error S n E x‖ ≤ 4 := by
  simp only [error,Set.indicator,Real.norm_eq_abs,abs_le]
  split_ifs <;> norm_num

theorem error_int (S : Mixing.System Z X) (n : ℕ) (he : MeasurableSet E) :
    Integrable (error S n E) S.measure :=
  (integrable_const _).mono' (error_meas S n he).aestronglyMeasurable
    (Eventually.of_forall (error_bound S n E))

theorem error_step (hi : i+1 < height n) (he : MeasurableSet E)
    (h₀ : OnLevel E (d.L n i)) (h₁ : OnLevel E (d.L n (i+1))) :
    (∫ x in d.L n i, error S n E x ∂S.measure) =
      ∫ x in d.L (n+1) i, error S (n+1) E x ∂S.measure := by
  rw [d.integral_cut (error_meas S n he) (error_int S n he) (by omega)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (d.meas (n+1) i)] with x hx
  have hi' : i < height n := by omega
  have hy : move S 1 x ∈ d.L (n+1) (i+1) := d.shifted (by rw [height_succ]; omega) hx
  have eq {u v : X} (h : u ∈ E ↔ v ∈ E) :
      E.indicator (1 : X → ℝ) u = E.indicator (1 : X → ℝ) v := by simp [Set.indicator,h]
  have a := eq (h₀ _ (d.second hi' hx) _ (d.first hi' hx))
  have b := eq (h₀ _ (d.third hi' hx) _ (d.first hi' hx))
  have a' := eq (h₁ _ (d.second hi hy) _ (d.first hi hy))
  have b' := eq (h₁ _ (d.third hi hy) _ (d.first hi hy))
  rw [← move_add] at a' b'
  simp only [error,← move_add]
  rw [add_comm 1 (offset e n),add_comm 1 (2*height n+1),
    show height n + 1 + (2*height n+1) = height (n+1) + 1 by rw [height_succ]; omega]
  rw [a,b,a',b']
  rcases d.pair_names hi hx h₀ h₁ with ⟨h,k⟩|⟨h,k⟩ <;> rw [eq h,eq k] <;> ring

end LightMixing.ThreeCut.Data
end
end

/-! ## LightMixing.ThreeCutLevel -/

/-! # The exact half-sum formula away from the top of a three-cut tower -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical symmDiff
namespace LightMixing.ThreeCut.Data
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
  (d : Data S e) {n i : ℕ} {A B : Set X}

theorem error_zero (hi : i+1 < height n) (hb : MeasurableSet B) (ub : uniform d.L n B) :
    (∫ x in d.L n i, error S n B x ∂S.measure) = 0 := by
  let a := fun m ↦ ∫ x in d.L m i, error S m B x ∂S.measure
  have he : ∀ m ≥ n, a m = a n := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hi' := hi.trans_le (height_mono.monotone hk)
      refine Eq.trans (d.error_step hi' hb ?_ ?_).symm ih
      · exact fun x hx y hy ↦ ub i (by omega) _ (d.nested (by omega) hk hx)
          _ (d.nested (by omega) hk hy)
      · exact fun x hx y hy ↦ ub _ hi _ (d.nested hi hk hx) _ (d.nested hi hk hy)
  have ht : Tendsto (fun m ↦ 4 * S.measure.real (d.L m 0)) atTop (𝓝 0) := by
    simpa using d.base_vanish.const_mul 4
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm
  have h := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top S.measure (d.L m i))
    (Eventually.of_forall (error_bound S m B))
  rw [d.measure_level ((show i < height n by omega).trans_le (height_mono.monotone hm))] at h
  change ‖a n‖ ≤ _
  rw [← he _ hm]
  exact h

theorem error_on_good (ha : MeasurableSet A) (ua : uniform d.L n A)
    (hb : MeasurableSet B) (ub : uniform d.L n B) (hi : i+1 < height n) :
    (∫ x in d.L n i, A.indicator (error S n B) x ∂S.measure) = 0 := by
  by_cases h : ∃ x ∈ d.L n i, x ∈ A
  · obtain ⟨x,hx,hA⟩ := h
    rw [setIntegral_indicator ha,inter_eq_self_of_subset_left
      (show d.L n i ⊆ A from fun y hy ↦ (ua _ (by omega) x hx y hy).mp hA)]
    exact d.error_zero hi hb ub
  · push Not at h
    refine Eq.trans (integral_congr_ae ?_) (integral_zero X ℝ)
    filter_upwards [ae_restrict_mem (d.meas n i)] with x hx using indicator_of_notMem (h _ hx) _

theorem error_total (ha : MeasurableSet A) (ua : uniform d.L n A)
    (hb : MeasurableSet B) (ub : uniform d.L n B) :
    ‖∫ x in A, error S n B x ∂S.measure‖ ≤
      4 * S.measure.real (d.L n 0) + 4 * S.measure.real (tower d.L n)ᶜ := by
  let f := A.indicator (error S n B)
  have hint : Integrable f S.measure := (error_int S n hb).indicator ha
  have bound (D : Set X) : ‖∫ x in D, f x ∂S.measure‖ ≤ 4 * S.measure.real D := by
    apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ A
    · rw [show f x = _ from indicator_of_mem hx (error S n B)]
      exact error_bound _ _ _ _
    · simp [f,hx]
  let j : Fin (height n) := ⟨height n - 1,by have := height_pos n; omega⟩
  have ht : (∫ x in tower d.L n, f x ∂S.measure) = ∫ x in d.L n j, f x ∂S.measure := by
    unfold tower
    rw [integral_iUnion_fintype (s := fun i : Fin (height n) ↦ d.L n i.val) (fun i ↦ d.meas n i.val)
      (fun i k h ↦ d.disjoint n _ _ i.isLt k.isLt (mt Fin.ext h))
      (fun _ ↦ hint.integrableOn)]
    apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    intro i _ hij
    apply d.error_on_good ha ua hb ub
    have hne : i.val ≠ height n - 1 := fun he ↦ hij (Fin.ext he)
    omega
  rw [← integral_indicator ha,← integral_add_compl (d.tower_meas n) hint,ht]
  have hz := bound (d.L n j)
  rw [d.measure_level j.isLt] at hz
  exact (norm_add_le _ _).trans (add_le_add hz (bound _))

end LightMixing.ThreeCut.Data
end
end

/-! ## LightMixing.ThreeCutCorrelation -/

/-! # Half-sum correlations for every binary spacer code -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Classical symmDiff
namespace LightMixing.ThreeCut
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
  {n i : ℕ} {A B C D : Set X}

def corr (S : Mixing.System Z X) (k : ℕ) (A B : Set X) :=
  S.measure.real (A ∩ move S k ⁻¹' B)

theorem corr_approx (S : Mixing.System Z X) (k : ℕ)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C) (hd : MeasurableSet D) :
    |corr S k A B - corr S k C D| ≤ S.measure.real (A ∆ C) + S.measure.real (B ∆ D) := by
  have h := (move_preserves S k).measurable
  apply (abs_measureReal_sub_le_measureReal_symmDiff (μ := S.measure)
    (ha.inter (h hb)).nullMeasurableSet (hc.inter (h hd)).nullMeasurableSet).trans
  rw [← (move_preserves S k).measureReal_preimage (hb.symmDiff hd).nullMeasurableSet]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro x hx
  simp only [mem_symmDiff,mem_inter_iff,mem_preimage,mem_union] at hx ⊢
  tauto

theorem error_corr (S : Mixing.System Z X) (n : ℕ) (A : Set X) (hb : MeasurableSet B) :
    (∫ x in A, Data.error S n B x ∂S.measure) =
      2 * corr S (height n+1) A B - corr S 0 A B - corr S 1 A B := by
  let f (k : ℕ) := fun x ↦ B.indicator (1 : X → ℝ) (move S k x)
  have hf (k) : Integrable (f k) S.measure :=
    (move_preserves S k).integrable_comp_of_integrable ((integrable_const (1:ℝ)).indicator hb)
  have he (k) : (∫ x in A, f k x ∂S.measure) = corr S k A B := by
    have hh : f k = (move S k ⁻¹' B).indicator (1 : X → ℝ) := by
      ext x
      simp [f,Set.indicator]
    rw [hh,setIntegral_indicator ((move_preserves S k).measurable hb)]
    simp [corr]
  have hsub : Integrable (fun x ↦ 2 * f (height n+1) x - f 0 x) S.measure :=
    ((hf _).const_mul _).sub (hf _)
  have hfun : Data.error S n B = fun x ↦ 2 * f (height n+1) x - f 0 x - f 1 x := by
    ext x
    simp only [Data.error,f,move_zero,id_eq]
  have hm : Integrable (fun x ↦ 2 * f (height n+1) x) S.measure := (hf _).const_mul _
  rw [hfun,integral_sub hsub.integrableOn (hf _).integrableOn,
    integral_sub hm.integrableOn (hf _).integrableOn,integral_const_mul,he,he,he]

namespace Data
variable (d : Data S e)
include d

theorem corr_limit (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Tendsto (fun n ↦ corr S (height n+1) A B) atTop
      (𝓝 ((corr S 0 A B + corr S 1 A B) / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 16 := by positivity
  filter_upwards [d.approximate A ha _ he,d.approximate B hb _ he,
    d.exhaust.eventually (gt_mem_nhds he),d.base_vanish.eventually (gt_mem_nhds he)]
    with n h₁ h₂ h₃ h₄
  obtain ⟨C,hc,uc,ac⟩ := h₁
  obtain ⟨D,hd,ud,bd⟩ := h₂
  have hm := d.error_total hc uc hd ud
  rw [error_corr _ _ _ hd,Real.norm_eq_abs,abs_le] at hm
  have hh (k) := abs_le.mp (corr_approx S k ha hb hc hd)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hh (height n+1),hh 0,hh 1]

end Data
end LightMixing.ThreeCut
end
end

/-! ## LightMixing.ThreeCutOperator -/

/-! # The operator limit and support generation -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff
namespace LightMixing.ThreeCut
open ContinuousLinearMap
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
  (d : Data S e)

def times (n : ℕ) : Z := Multiplicative.ofAdd ((height n + 1 : ℕ) : ℤ)

def limit : Ultrafilter Z := (Ultrafilter.of atTop).map times

theorem limit_free : limit ∈ freeUltrafilters Z := by
  have hi : Function.Injective times := by
    intro n m h
    have hm := Multiplicative.ofAdd.injective h
    apply height_mono.injective
    omega
  have ht : Tendsto times atTop cofinite := by
    simpa only [Nat.cofinite_eq_atTop] using hi.tendsto_cofinite
  exact (Filter.map_mono (Ultrafilter.of_le _)).trans ht

namespace Data
include d
theorem half_sum (v) :
    ultrafilterOperator S.koopmanRep limit v =
      (1/2 : ℝ) • (v + S.koopmanRep (Multiplicative.ofAdd (1 : ℤ)) v) := by
  let a := Multiplicative.ofAdd (1 : ℤ)
  let Q : Lp ℂ 2 S.measure →L[ℂ] Lp ℂ 2 S.measure :=
    (1/2 : ℝ) • (S.koopmanRep 1 + S.koopmanRep a)
  have he : ultrafilterOperator S.koopmanRep limit - Q = 0 := by
    apply zero_of_event_coefficients S
    intro A B ha hb
    rw [sub_apply,inner_sub_right]
    apply sub_eq_zero.mpr
    have ht := tendsto_ultrafilterOperator_coeff S.koopmanRep limit (eventVector S ha) (eventVector S hb)
    simp only [koopman_event_coeff] at ht
    have hu : Tendsto (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) (limit : Filter Z)
        (𝓝 ((corr S 0 A B + corr S 1 A B) / 2)) :=
      tendsto_map'_iff.mpr ((d.corr_limit ha hb).mono_left (Ultrafilter.of_le _))
    rw [tendsto_nhds_unique ht ((Complex.continuous_ofReal.tendsto _).comp hu)]
    have hQ (w) : Q w = (1/2 : ℝ) •
        (S.koopmanRep (Multiplicative.ofAdd (0:ℤ)) w + S.koopmanRep a w) := rfl
    rw [hQ]
    simp only [inner_smul_right_eq_smul,inner_add_right,
      koopman_event_coeff,Complex.real_smul,corr,move,Nat.cast_zero,Nat.cast_one,
      a,Complex.ofReal_div,Complex.ofReal_add,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [sub_eq_zero.mp he]
  simp [Q,a]

theorem full [MeasurableSpace.CountablySeparated X]
    (hf : ∀ᵐ x ∂S.measure, ∀ n : ℤ, n ≠ 0 → S.act (Multiplicative.ofAdd n) x ≠ x) :
    S.IsSupportGenerated (freeUltrafilters Z) := by
  refine lemma5_1 S hf limit_free {0,1} (by simp) (fun _ ↦ 1/2) (by intros; norm_num) ?_
  intro f
  rw [d.half_sum,Finset.sum_pair (by decide : (0:ℤ) ≠ 1),smul_add]
  simp

end Data
end LightMixing.ThreeCut
end
end

/-! ## LightMixing.ThreeCutColumn -/

/-! # Detecting events on the first ninth of a tower -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical symmDiff
namespace LightMixing.ThreeCut.Data
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
  (d : Data S e) {m n i : ℕ} {A B C : Set X}

def column (m n : ℕ) := ⋃ i : Fin (height n), d.L m i

theorem column_meas (m n : ℕ) : MeasurableSet (d.column m n) :=
  MeasurableSet.iUnion fun _ ↦ d.meas _ _

theorem sum_column (hm : n ≤ m) (ha : MeasurableSet A) :
    S.measure.real (A ∩ d.column m n) =
      ∑ i : Fin (height n), S.measure.real (A ∩ d.L m i) := by
  rw [column,inter_iUnion]
  apply measureReal_iUnion_fintype
  · intro i j h
    exact (d.disjoint m _ _ (i.isLt.trans_le (height_mono.monotone hm))
      (j.isLt.trans_le (height_mono.monotone hm)) (mt Fin.ext h)).mono
      inter_subset_right inter_subset_right
  · exact fun _ ↦ ha.inter (d.meas _ _)
  · exact fun _ ↦ measure_ne_top _ _

theorem column_ninth (ha : MeasurableSet A) (ua : uniform d.L n A) :
    S.measure.real (A ∩ tower d.L n) = 9 * S.measure.real (A ∩ d.column (n+2) n) := by
  change S.measure.real (A ∩ d.column n n) = _
  rw [d.sum_column le_rfl ha,d.sum_column (by omega) ha,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsub := d.nested (m := n+2) i.isLt (by omega)
  by_cases h : ∃ x ∈ d.L n i, x ∈ A
  · obtain ⟨x,hx,hA⟩ := h
    have hs : d.L n i ⊆ A := fun y hy ↦ (ua _ i.isLt x hx y hy).mp hA
    rw [inter_eq_self_of_subset_right hs,inter_eq_self_of_subset_right (hsub.trans hs),
      d.measure_level i.isLt,d.measure_level (n := n+2) (i := i)
        (i.isLt.trans_le (height_mono.monotone (by omega))),
      d.level_step_mass n,d.level_step_mass (n+1)]
    ring
  · have he : _root_.Disjoint A (d.L n i) :=
      Set.disjoint_left.mpr fun x hA hx ↦ h ⟨x,hx,hA⟩
    rw [he.inter_eq,(he.mono_right hsub).inter_eq]
    simp

theorem inter_le (μ : Measure X) [IsFiniteMeasure μ] (A B C : Set X) :
    μ.real (A ∩ C) ≤ μ.real (A ∆ B) + μ.real (B ∩ C) := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  exact fun x hx ↦ if h : x ∈ B then .inr ⟨h,hx.2⟩ else .inl (.inl ⟨hx.1,h⟩)

theorem whole_le (μ : Measure X) [IsFiniteMeasure μ] (A C : Set X) :
    μ.real A ≤ μ.real (A ∩ C) + μ.real Cᶜ := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  exact fun x hx ↦ if h : x ∈ C then .inl ⟨hx,h⟩ else .inr h

theorem detect (ha : MeasurableSet A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, S.measure.real A ≤ 9 * S.measure.real (A ∩ d.column (n+2) n) + ε := by
  have hδ : 0 < ε/11 := by positivity
  filter_upwards [d.approximate A ha _ hδ,d.exhaust.eventually (gt_mem_nhds hδ)] with n hn ho
  obtain ⟨B,hb,ub,hab⟩ := hn
  have h := inter_le S.measure B A (d.column (n+2) n)
  rw [symmDiff_comm B A] at h
  linarith [whole_le S.measure A (tower d.L n),inter_le S.measure A B (tower d.L n),
    d.column_ninth hb ub]

end LightMixing.ThreeCut.Data
end
end

/-! ## LightMixing.ThreeCutErgodic -/

/-! # Ergodicity of every three-cut map -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical symmDiff
namespace LightMixing.ThreeCut
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
  {m n i k : ℕ} {A B : Set X}

theorem inv_pow (h : move S 1 ⁻¹' A =ᵐ[S.measure] A) (k : ℕ) :
    move S k ⁻¹' A =ᵐ[S.measure] A := by
  induction k with
  | zero => rw [move_zero,preimage_id]
  | succ k ih =>
    have hh := (move_preserves S 1).quasiMeasurePreserving.ae_eq_comp ih
    apply EventuallyEq.trans _ h
    filter_upwards [hh] with x hx
    change (move S (k+1) x ∈ A) = (move S 1 x ∈ A)
    rw [move_add]
    exact hx

namespace Data
variable (d : Data S e)

theorem level_inv (ha : MeasurableSet A) (h : move S 1 ⁻¹' A =ᵐ[S.measure] A)
    (hi : i < height n) :
    S.measure.real (A ∩ d.L n i) = S.measure.real (A ∩ d.L n 0) := by
  have hh := d.shift n 0 i (by omega)
  rw [zero_add] at hh
  rw [← (move_preserves S i).measureReal_preimage (ha.inter (d.meas n i)).nullMeasurableSet,
    preimage_inter,hh]
  apply measureReal_congr
  filter_upwards [inv_pow h i] with x hx
  exact propext (and_congr_left' (Iff.of_eq hx))

theorem tower_error (ha : MeasurableSet A) (h : move S 1 ⁻¹' A =ᵐ[S.measure] A)
    (hb : MeasurableSet B) (ub : uniform d.L n B) :
    min (S.measure.real (A ∩ tower d.L n)) (S.measure.real (Aᶜ ∩ tower d.L n)) ≤
      S.measure.real (A ∆ B) := by
  have hc : move S 1 ⁻¹' Aᶜ =ᵐ[S.measure] Aᶜ := by
    filter_upwards [h] with x hx using congrArg Not hx
  have hs (i : Fin (height n)) :
      min (S.measure.real (A ∩ d.L n 0)) (S.measure.real (Aᶜ ∩ d.L n 0)) ≤
        S.measure.real ((A ∆ B) ∩ d.L n i) := by
    rw [← d.level_inv ha h i.isLt,← d.level_inv ha.compl hc i.isLt]
    by_cases hB : ∃ x ∈ d.L n i, x ∈ B
    · obtain ⟨x,hx,hB⟩ := hB
      refine (min_le_right _ _).trans (measureReal_mono ?_)
      exact fun y hy ↦ ⟨Or.inr ⟨(ub i i.isLt x hx y hy.2).mp hB,hy.1⟩,hy.2⟩
    · refine (min_le_left _ _).trans (measureReal_mono ?_)
      exact fun y hy ↦ ⟨Or.inl ⟨hy.1,fun hyB ↦ hB ⟨y,hy.2,hyB⟩⟩,hy.2⟩
  apply le_trans _ (measureReal_mono (μ := S.measure)
    (inter_subset_left (s := A ∆ B) (t := d.column n n)))
  change min (S.measure.real (A ∩ d.column n n)) (S.measure.real (Aᶜ ∩ d.column n n)) ≤ _
  rw [d.sum_column le_rfl ha,d.sum_column le_rfl ha.compl,d.sum_column le_rfl (ha.symmDiff hb)]
  simp_rw [fun i : Fin (height n) ↦ d.level_inv ha h i.isLt,
    fun i : Fin (height n) ↦ d.level_inv ha.compl hc i.isLt]
  rcases le_total (S.measure.real (A ∩ d.L n 0)) (S.measure.real (Aᶜ ∩ d.L n 0)) with h₁|h₁
  · apply (min_le_left _ _).trans
    exact Finset.sum_le_sum fun i _ ↦ by simpa only [min_eq_left h₁] using hs i
  · apply (min_le_right _ _).trans
    exact Finset.sum_le_sum fun i _ ↦ by simpa only [min_eq_right h₁] using hs i

include d in
theorem trivial (ha : MeasurableSet A) (h : move S 1 ⁻¹' A =ᵐ[S.measure] A) :
    S.measure A = 0 ∨ S.measure Aᶜ = 0 := by
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _),← measureReal_eq_zero_iff (measure_ne_top _ _)]
  by_contra! hh
  have hpos : 0 < min (S.measure.real A) (S.measure.real Aᶜ) :=
    lt_min (lt_of_le_of_ne measureReal_nonneg hh.1.symm) (lt_of_le_of_ne measureReal_nonneg hh.2.symm)
  have he := half_pos hpos
  obtain ⟨n,⟨B,hb,ub,hB⟩,ho⟩ :=
    ((d.approximate _ ha _ he).and (d.exhaust.eventually (gt_mem_nhds he))).exists
  rcases le_min_iff.mp (le_refl (min (S.measure.real A) (S.measure.real Aᶜ))) with ⟨h₁,h₂⟩
  rcases min_le_iff.mp (d.tower_error ha h hb ub) with hl|hl
  · linarith [whole_le S.measure A (tower d.L n)]
  · linarith [whole_le S.measure Aᶜ (tower d.L n)]

include d in
theorem ergodic : Ergodic (move S 1) S.measure := by
  refine ⟨move_preserves S 1,?_⟩
  apply PreErgodic.of_preimage_eq (move_preserves S 1).quasiMeasurePreserving
  intro A ha h
  rw [eventuallyEmptyOrUniv_iff']
  simpa using d.trivial ha (by rw [h])

end Data
end LightMixing.ThreeCut
end
end

/-! ## LightMixing.ThreeCutFree -/

/-! # Freeness of the integer action -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace LightMixing.ThreeCut
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
  {k : ℕ} {g : Z}

theorem inverse_left (S : Mixing.System Z X) (g : Z) (x : X) :
    S.act g⁻¹ (S.act g x) = x := by
  rw [← Function.comp_apply (f := S.act g⁻¹), ← S.act_mul, inv_mul_cancel,S.act_one,id_eq]

theorem abs_case (g : Z) : Multiplicative.ofAdd (g.toAdd.natAbs : ℤ) = g ∨
    Multiplicative.ofAdd (g.toAdd.natAbs : ℤ) = g⁻¹ := by
  rcases le_total 0 g.toAdd with h|h
  · left
    apply Multiplicative.toAdd.injective
    change (g.toAdd.natAbs : ℤ) = g.toAdd
    omega
  · right
    apply Multiplicative.toAdd.injective
    change (g.toAdd.natAbs : ℤ) = -g.toAdd
    omega

namespace Data
variable (d : Data S e) [MeasurableEq X]
include d

theorem free_nat (hk : 0 < k) : ∀ᵐ x ∂S.measure, move S k x ≠ x := by
  let A := {x | move S k x = x}
  have ha : MeasurableSet A := measurableSet_eq_fun (move_preserves S k).measurable measurable_id
  have hi : move S 1 ⁻¹' A =ᵐ[S.measure] A := by
    apply Eventually.of_forall
    intro x
    apply propext
    change move S k (move S 1 x) = move S 1 x ↔ move S k x = x
    rw [← move_add,add_comm,move_add]
    exact Function.LeftInverse.injective (inverse_left S (Multiplicative.ofAdd ((1:ℕ):ℤ))) |>.eq_iff
  rcases d.trivial ha hi with hz|hz
  · exact ae_iff.mpr (by simpa only [not_not] using hz)
  obtain ⟨n,hn,ho⟩ := ((eventually_ge_atTop k).and
    (d.exhaust.eventually (gt_mem_nhds zero_lt_one))).exists
  have hkn := hn.trans_lt (height_gt n)
  have hs : d.L n 0 ⊆ Aᶜ := by
    intro x hx hfix
    have hy : move S k x ∈ d.L n k := by
      simpa only [zero_add] using d.shifted (k := k) (by omega) hx
    rw [show move S k x = x from hfix] at hy
    exact Set.disjoint_left.mp (d.disjoint n 0 k (height_pos n) hkn hk.ne) hx hy
  have h0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (measure_mono_null hs hz)
  change S.measure.real (tower d.L n)ᶜ < 1 at ho
  rw [measureReal_compl (d.tower_meas _),d.mass,h0,probReal_univ] at ho
  linarith

theorem free : ∀ᵐ x ∂S.measure, ∀ n : ℤ, n ≠ 0 → S.act (Multiplicative.ofAdd n) x ≠ x := by
  apply ae_all_iff.mpr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  filter_upwards [d.free_nat (Int.natAbs_pos.mpr hn)] with x hx
  intro _ he
  apply hx
  unfold move
  rcases abs_case (Multiplicative.ofAdd n) with h|h
  · exact (congrArg (fun g ↦ S.act g x) h).trans he
  · refine (congrArg (fun g ↦ S.act g x) h).trans ?_
    exact (congrArg (S.act (Multiplicative.ofAdd n)⁻¹) he.symm).trans (inverse_left S _ _)

end Data
end LightMixing.ThreeCut
end
end

/-! ## LightMixing.ThreeCutGap -/

/-! # Rigidity events must be invariant under a single step -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical symmDiff
namespace LightMixing.ThreeCut
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
  {m n i k : ℕ} {A B : Set X}

def gap (S : Mixing.System Z X) (k : ℕ) (A : Set X) := A ∆ (move S k ⁻¹' A)

theorem gap_meas (S : Mixing.System Z X) (k : ℕ) (ha : MeasurableSet A) :
    MeasurableSet (gap S k A) := ha.symmDiff ((move_preserves S k).measurable ha)

theorem gap_le (S : Mixing.System Z X) (k : ℕ) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (C : Set X) : S.measure.real (gap S k A ∩ C) ≤
      2 * S.measure.real (A ∆ B) + S.measure.real (gap S k B ∩ C) := by
  apply (Data.inter_le S.measure (gap S k A) (gap S k B) C).trans
  refine add_le_add ?_ le_rfl
  rw [two_mul]
  have hh : gap S k A ∆ gap S k B ⊆ (A ∆ B) ∪ move S k ⁻¹' (A ∆ B) := by
    intro x hx
    simp only [gap,mem_symmDiff,mem_preimage,mem_union] at hx ⊢
    tauto
  apply (measureReal_mono hh).trans
  have h := measureReal_union_le (μ := S.measure) (A ∆ B) (move S k ⁻¹' (A ∆ B))
  rwa [(move_preserves S k).measureReal_preimage (ha.symmDiff hb).nullMeasurableSet] at h

namespace Data
variable (d : Data S e)

theorem column_gap (hk : height n < k) (hk' : k ≤ height (n+1))
    (hb : MeasurableSet B) (ub : uniform d.L (n+1) B) :
    S.measure.real (gap S 1 B ∩ d.column (n+2) n) ≤ 2 * S.measure.real (gap S k B) := by
  let m := n+1
  let s := height m+1-k
  let D := offset e m
  have hh := height_succ n
  have he : k + s = height m+1 := by dsimp [m,s]; omega
  have hsub : gap S 1 B ∩ d.column (n+2) n ⊆
      (move S s ⁻¹' gap S k B) ∪ (move S (D+s) ⁻¹' gap S k B) := by
    rintro x ⟨hbad,hx⟩
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    have hi : i.val+1 < height m := by unfold m; omega
    have his : i.val+s < height m := by dsimp [s,m]; omega
    have hy : move S s x ∈ d.L (m+1) (i.val+s) :=
      d.shifted (his.trans (height_mono (Nat.lt_succ_self m))) hx
    have hpair := d.pair_names hi hx (ub i (by omega)) (ub _ hi)
    have hu := ub _ his _ (d.first his hy) _ (d.second his hy)
    change (move S s x ∈ B ↔ move S D (move S s x) ∈ B) at hu
    rw [← move_add] at hu
    simp only [gap,mem_symmDiff,mem_union,mem_preimage,← move_add] at hbad ⊢
    rw [he,show k+(D+s) = height m+1+D by omega]
    change ((move S (height m+1) x ∈ B ↔ x ∈ B) ∧
          (move S (height m+1+D) x ∈ B ↔ move S 1 x ∈ B)) ∨
        ((move S (height m+1) x ∈ B ↔ move S 1 x ∈ B) ∧
          (move S (height m+1+D) x ∈ B ↔ x ∈ B)) at hpair
    rcases hpair with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> rw [← hu,h₀,h₁] <;> tauto
  apply (measureReal_mono hsub).trans
  refine (measureReal_union_le _ _).trans ?_
  rw [(move_preserves S s).measureReal_preimage (gap_meas S k hb).nullMeasurableSet,
    (move_preserves S (D+s)).measureReal_preimage (gap_meas S k hb).nullMeasurableSet,two_mul]

include d in
theorem detect_gap (ha : MeasurableSet A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k, height n < k → k ≤ height (n+1) →
      S.measure.real (gap S 1 A) ≤ 18 * S.measure.real (gap S k A) + ε := by
  have hap := d.approximate A ha (ε/108) (by positivity)
  filter_upwards [d.detect (gap_meas S 1 ha) (show 0 < ε/2 by positivity),
    (tendsto_add_atTop_nat 1).eventually hap] with n hn hA
  obtain ⟨B,hb,ub,hab⟩ := hA
  intro k hk hk'
  have h₁ := gap_le S 1 ha hb (d.column (n+2) n)
  have h₂ := d.column_gap hk hk' hb ub
  have h₃ := gap_le S k hb ha univ
  rw [inter_univ,inter_univ,symmDiff_comm B A] at h₃
  linarith

include d in
theorem eventual_gap (ha : MeasurableSet A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, S.measure.real (gap S 1 A) ≤ 18 * S.measure.real (gap S k A) + ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (d.detect_gap ha he)
  filter_upwards [eventually_gt_atTop (height N)] with k hk
  have hex : ∃ m, k ≤ height m := ⟨k,(height_gt k).le⟩
  have hmin := Nat.find_spec hex
  have hlt : N < Nat.find hex := by
    by_contra! h
    exact (not_le.mpr hk) (hmin.trans (height_mono.monotone h))
  let n := Nat.find hex - 1
  have heq : n + 1 = Nat.find hex := by dsimp [n]; omega
  apply hN n (by omega) k
  · exact lt_of_not_ge (Nat.find_min hex (show n < Nat.find hex by omega))
  · rwa [heq]

end Data
end LightMixing.ThreeCut
end
end

/-! ## LightMixing.ThreeCutRigid -/

/-! # An escaping rigid event is invariant -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical symmDiff
namespace LightMixing.ThreeCut
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
  {p : Ultrafilter Z} {q : Measure (X × X)} {A : Set X}

theorem abs_escapes : Tendsto (fun g : Z ↦ g.toAdd.natAbs) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro n
  refine (Set.finite_singleton (Multiplicative.ofAdd (n:ℤ))).insert
    (Multiplicative.ofAdd (n:ℤ))⁻¹ |>.subset ?_
  intro g hg
  change g.toAdd.natAbs = n at hg
  subst n
  rcases abs_case g with h | h
  · exact Or.inr h.symm
  · left
    rw [h,inv_inv]

theorem absolute_return (S : Mixing.System Z X) (ha : MeasurableSet A) (g : Z) :
    S.measure.real (A ∩ move S g.toAdd.natAbs ⁻¹' A) =
      S.measure.real (A ∩ S.act g ⁻¹' A) := by
  unfold move
  rcases abs_case g with h|h
  · rw [h]
  rw [h,← (S.preserves g).measureReal_preimage
      (ha.inter ((S.preserves _).measurable ha)).nullMeasurableSet,
    preimage_inter,← preimage_comp,← S.act_mul,inv_mul_cancel,S.act_one,preimage_id,inter_comm]

theorem gap_formula (S : Mixing.System Z X) (ha : MeasurableSet A) (g : Z) :
    S.measure.real (gap S g.toAdd.natAbs A) =
      2 * (S.measure.real A - S.measure.real (A ∩ S.act g ⁻¹' A)) := by
  rw [← absolute_return S ha g]
  let k := g.toAdd.natAbs
  have hm := (move_preserves S k).measurable ha
  have h := measureReal_inter_add_sdiff (μ := S.measure) (s := move S k ⁻¹' A) ha
  rw [inter_comm,(move_preserves S k).measureReal_preimage ha.nullMeasurableSet] at h
  rw [gap,measureReal_symmDiff_eq ha hm]
  change S.measure.real (A \ (move S k ⁻¹' A)) + S.measure.real ((move S k ⁻¹' A) \ A) =
    2 * (S.measure.real A - S.measure.real (A ∩ move S k ⁻¹' A))
  linarith [measureReal_inter_add_sdiff (μ := S.measure) (s := A) hm]

namespace Data
variable (d : Data S e)
include d

theorem rigid_event (hp : p ∈ freeUltrafilters Z) (hq : S.LimitCoupling p q)
    (ha : MeasurableSet A) (he : ∀ᵐ z ∂q, z.1 ∈ A ↔ z.2 ∈ A) :
    move S 1 ⁻¹' A =ᵐ[S.measure] A := by
  have hrect : q.real (A ×ˢ A) = S.measure.real A := by
    rw [← hq.joining.fst.measureReal_preimage ha.nullMeasurableSet]
    apply measureReal_congr
    filter_upwards [he] with z hz
    exact propext ⟨fun h ↦ h.1,fun h ↦ ⟨h,hz.mp h⟩⟩
  have hl : Tendsto (fun g : Z ↦ S.measure.real (gap S g.toAdd.natAbs A))
      (p : Filter Z) (𝓝 0) := by
    simp only [gap_formula S ha]
    have ht := ((hq.real_limit ha ha).const_sub (S.measure.real A)).const_mul 2
    rwa [hrect,sub_self,mul_zero] at ht
  symm
  rw [← measure_symmDiff_eq_zero_iff,← measureReal_eq_zero_iff (measure_ne_top _ _)]
  change S.measure.real (gap S 1 A) = 0
  apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  have ht := (hl.const_mul 18).add_const ε
  apply ge_of_tendsto (by simpa only [mul_zero] using ht :
    Tendsto (fun g : Z ↦ 18 * S.measure.real (gap S g.toAdd.natAbs A) + ε) (p : Filter Z) (𝓝 (0 + ε)))
  exact (abs_escapes.mono_left hp).eventually (d.eventual_gap ha hε)

end Data
end LightMixing.ThreeCut
end
end

/-! ## LightMixing.ThreeCutMild -/

/-! # Mild mixing and both binary extensions, uniformly in the spacer code -/

section
noncomputable section
open MeasureTheory Filter Set Mixing MeasurableSpace
open scoped Topology Classical
namespace LightMixing.ThreeCut.Data
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {S : Mixing.System Z X} {e : ℕ → Bool} (d : Data S e)
include d

theorem constant_of_fixed {p : Ultrafilter Z} (hp : p ∈ freeUltrafilters Z)
    {v : Lp ℂ 2 S.measure} (hv : ultrafilterOperator S.koopmanRep p v = v) :
    ∃ c : ℂ, (v : X → ℂ) =ᵐ[S.measure] fun _ ↦ c := by
  obtain ⟨q,hq⟩ := S.exists_limitCoupling p
  obtain ⟨f,hf,hi⟩ := measurable_injection_nat_bool_of_countablySeparated ℂ
  have hm := (Lp.stronglyMeasurable v).measurable
  have h (n : ℕ) : ∀ᵐ x ∂S.measure, f (v (move S 1 x)) n = f (v x) n := by
    have ha : MeasurableSet {x | f (v x) n = true} :=
      ((measurable_pi_apply n).comp (hf.comp hm)) (measurableSet_singleton true)
    have he : ∀ᵐ z ∂q, f (v z.1) n = true ↔ f (v z.2) n = true := by
      filter_upwards [hq.fixed_diagonal hv] with z hz
      rw [hz]
    filter_upwards [d.rigid_event hp hq ha he] with x hx
    have hh : f (v (move S 1 x)) n = true ↔ f (v x) n = true := Iff.of_eq hx
    simpa using hh
  apply d.ergodic.ae_eq_const_of_ae_eq_comp₀ hm.nullMeasurable
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact hi (funext hx)

theorem mild : IsMildlyMixing S.koopmanZeroRep := by
  rintro f ⟨g,hg,hf⟩
  obtain ⟨p,hp,he⟩ := exists_freeIdempotent_fixed_of_rigidAlong _ g hg f hf
  have hT : Intertwines S.koopmanZeroRep S.koopmanRep (meanZero S.measure).subtypeL :=
    fun _ _ ↦ rfl
  have hh := (hT.ultrafilter p f).symm
  rw [he] at hh
  obtain ⟨c,hc⟩ := d.constant_of_fixed (v := f.val) hp.1 hh
  have h0 := (mem_meanZero_iff_integral _ _).mp f.property
  rw [integral_congr_ae hc,integral_const,probReal_univ,one_smul] at h0
  apply Subtype.ext
  apply Lp.ext
  exact hc.trans (by rw [h0]; exact (Lp.coeFn_zero _ _ _).symm)

local instance : Countable Z := Multiplicative.toAdd.injective.countable

theorem theorem5_2 :
    IsMildlyMixing S.koopmanZeroRep ∧ S.IsSupportGenerated (freeUltrafilters Z) ∧
    ∃ (c : SignCocycle S) (b : SignCocycle c.system),
      c.binary.OddMixing ∧ IsMildlyMixing c.system.koopmanZeroRep ∧
      IsMildlyMixing b.system.koopmanZeroRep ∧
      b.system.IsSupportGenerated (freeUltrafilters Z) ∧
      c.system.InSupportClosure (freeUltrafilters Z) ∧
      ¬ c.system.IsSupportGenerated (freeUltrafilters Z) ∧
      (∀ A, MeasurableSet A → (MeasurableSet[c.system.supportSigma (freeUltrafilters Z)] A ↔
        ∃ B : Set X, MeasurableSet B ∧ A =ᵐ[c.system.measure] Prod.fst ⁻¹' B)) ∧
      FiniteRectangleLimit c.system limit (fun _ : Bool × Bool ↦ 1/4)
        (fun i ↦ c.binary.quarter (Multiplicative.ofAdd (1 : ℤ)) i) := by
  have hfree : ∀ᵐ x ∂S.measure, ∀ g : Z, g ≠ 1 → S.act g x ≠ x := by
    filter_upwards [d.free] with x hx
    exact fun g hg ↦ hx g.toAdd hg
  have hgen := d.full d.free
  obtain ⟨c,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,_⟩ :=
    proper_extensions hfree d.mild hgen limit_free (by decide : Multiplicative.ofAdd (1:ℤ) ≠ 1) d.half_sum
  exact ⟨d.mild,hgen,c,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

end LightMixing.ThreeCut.Data
end
end
