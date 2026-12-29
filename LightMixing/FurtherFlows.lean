module

public import LightMixing.Covers
public import LightMixing.FlowExamples
public import LightMixing.ProperFactor
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mixing.FMZDisintegration
public import Mixing.FMZGeneration

@[expose] public section

/-! ## LightMixing.ExamplesReversal -/

/-! # The reversible simple-spectrum step of the five-interval argument

For an involutive reversing map J let D be J followed by complex
conjugation. An equivalent argument to the spectral projection proof uses
a single cyclic vector, and does not require choosing a spectral model. -/

section

namespace LightMixing

open Mixing
open scoped InnerProductSpace

variable {G H K : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A reversal-orthogonal intertwiner into a cyclic representation vanishes.
The symmetry and reversal equations are those of an antiunitary involution.
For a real joining operator A the last hypothesis follows from A*JA = 0. -/
theorem zero_of_cyclic_reversal
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (V : G →* (K ≃ₗᵢ[ℂ] K))
    (z : K) (hcyc : ∀ x : K, (∀ g, ⟪x,V g z⟫_ℂ = 0) → x = 0)
    (D : K → K) (hD : Function.Involutive D) (hD0 : D 0 = 0)
    (hsym : ∀ x y, ⟪D x,y⟫_ℂ = ⟪D y,x⟫_ℂ)
    (hrev : ∀ g x, D (V g x) = V g⁻¹ (D x))
    (A : H →L[ℂ] K) (hi : Intertwines U V A)
    (ho : ∀ x, A.adjoint (D (A x)) = 0) : A = 0 := by
  have ha : ∀ g x y, ⟪V g⁻¹ x,y⟫_ℂ = ⟪x,V g y⟫_ℂ := by
    intro g x y
    have h : (V g : K →L[ℂ] K).adjoint x = V g⁻¹ x := by
      rw [LinearIsometryEquiv.adjoint_eq_symm,map_inv]
      rfl
    rw [← h]
    exact (V g : K →L[ℂ] K).adjoint_inner_left _ _
  have he : D (A (A.adjoint z)) = A (A.adjoint (D z)) := by
    apply sub_eq_zero.mp
    apply hcyc
    intro g
    rw [inner_sub_left,sub_eq_zero,hsym,hrev,ha,← hi,← hi.adjoint,
      ← A.adjoint_inner_left,A.adjoint_inner_right]
  have hz : D (A (A.adjoint z)) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      _ = ⟪A (A.adjoint (D z)), D (A (A.adjoint z))⟫_ℂ := by rw [he]
      _ = 0 := by rw [← A.adjoint_inner_right,ho,inner_zero_right]
  have hz' : A.adjoint z = 0 := by
    have h := hD.injective (hz.trans hD0.symm)
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [A.adjoint_inner_left,h,inner_zero_right]
  apply ContinuousLinearMap.ext
  intro x
  rw [zero_apply]
  apply hcyc
  intro g
  rw [← A.adjoint_inner_right, hi.adjoint,hz',map_zero,inner_zero_right]

/-- Application to the centered operators of actual joinings. -/
theorem disjoint_of_cyclic_reversal
    {Γ X Y : Type*} [CommGroup Γ] [MeasurableSpace X] [MeasurableSpace Y]
    (S : Mixing.System Γ X) (T : Mixing.System Γ Y)
    (z : meanZero S.measure)
    (hcyc : ∀ x : meanZero S.measure, (∀ g, ⟪x,S.koopmanZeroRep g z⟫_ℂ = 0) → x = 0)
    (D : meanZero S.measure → meanZero S.measure)
    (hD : Function.Involutive D) (hD0 : D 0 = 0)
    (hsym : ∀ x y, ⟪D x,y⟫_ℂ = ⟪D y,x⟫_ℂ)
    (hrev : ∀ g x, D (S.koopmanZeroRep g x) = S.koopmanZeroRep g⁻¹ (D x))
    (ho : ∀ {μ}, ∀ h : IsJoining S T μ, ∀ x,
      h.crossOperator.adjoint (D (h.crossOperator x)) = 0) :
    Mixing.Disjoint S T := by
  intro μ h
  exact h.eq_prod_of_crossOperator_zero
    (zero_of_cyclic_reversal _ _ z hcyc D hD hD0 hsym hrev _
      h.crossOperator_intertwines (ho h))

end LightMixing
end

/-! ## LightMixing.ExamplesRoofFractions -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory Set Filter Exchange LinearRoof
open scoped Topology


namespace DoubleRoof
open Keane

/-- Positive continued-fraction digits, starting with index zero
for the first digit after the integer part. -/
def quotient (a : ℝ) (j : ℕ) := ⌊1 / fractionalTail a j⌋.toNat

def quotients (a : ℝ) (j n : ℕ) :=
  List.ofFn (fun i : Fin n ↦ quotient a (j+i.val))

/-- Denominator of the convergent after n positive digits. -/
def denominator (a : ℝ) (n : ℕ) := continuant (quotients a 0 n)

def CommonDenominators (a b : ℝ) : Prop :=
  ∀ N : ℕ, ∃ i j, N ≤ denominator a i ∧ denominator a i = denominator b j

variable {a b : ℝ}

theorem digit_facts (ha : BoundedQuotients a) (j : ℕ) :
    fractionalTail a j ∈ Ioo (0:ℝ) 1 ∧ 0 < quotient a j ∧
      fractionalTail a j = 1 / ((quotient a j : ℝ) + fractionalTail a (j+1)) := by
  obtain ⟨_,h⟩ := ha
  obtain ⟨hu,hd,_⟩ := h j
  refine ⟨hu,by unfold quotient; omega,?_⟩
  have he : (quotient a j : ℤ) = ⌊1 / fractionalTail a j⌋ :=
    Int.toNat_of_nonneg (by omega)
  have hh : (quotient a j : ℝ) = (⌊1 / fractionalTail a j⌋ : ℝ) := by
    exact_mod_cast he
  rw [fractionalTail,hh,add_comm,Int.fract_add_floor,one_div_one_div]

def tail_data (ha : BoundedQuotients a) (j n : ℕ) :
    TailData (fractionalTail a j) (act (quotients a j n) (1,0)) := by
  induction n generalizing j with
  | zero =>
    simp only [quotients,List.ofFn_zero]
    exact TailData.empty (digit_facts ha _).1
  | succ n ih =>
    have hs : quotients a j (n+1) = quotient a j :: quotients a (j+1) n := by
      rw [quotients,List.ofFn_succ,quotients]
      simp [add_assoc,add_comm 1]
    rw [hs,(digit_facts ha j).2.2]
    exact (ih (j+1)).prepend _ (digit_facts ha _).2.1

def approx (ha : BoundedQuotients a) (n : ℕ) : Approx a := (tail_data ha 0 n).approx

theorem common_approximations (ha : BoundedQuotients a) (hb : BoundedQuotients b)
    (hc : CommonDenominators a b) :
    ∃ (r : ℕ → Approx a) (s : ℕ → Approx b), Tendsto (fun j ↦ (r j).q) atTop atTop ∧
      ∀ j, (r j).q = (s j).q := by
  unfold CommonDenominators at hc
  choose i j hij he using hc
  exact ⟨fun n ↦ approx ha (i n),fun n ↦ approx hb (j n),
    tendsto_atTop_mono hij tendsto_id,he⟩

/-- The Keane pair satisfies the arithmetic hypotheses with the actual
continued-fraction denominators of both rotations. -/
theorem keane_parameters (E : Expansion) :
    Independent (E.x 0) (Int.fract (1 / E.x 0)) ∧
    BoundedQuotients (E.x 0) ∧ BoundedQuotients (Int.fract (1 / E.x 0)) ∧
    CommonDenominators (E.x 0) (Int.fract (1 / E.x 0)) := by
  rw [E.shifted]
  refine ⟨E.independent,keane_bounded E 0,keane_bounded E 1,?_⟩
  have hd (j n) : fractionalTail (E.x j) n = E.x (j+n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [fractionalTail,ih,E.shifted,add_assoc]
  have he (j n) : denominator (E.x j) n = continuant (block j n) := by
    simp only [denominator,quotients,quotient,block,hd,E.digit_eq,zero_add,Int.toNat_natCast]
  intro N
  obtain ⟨k,hk⟩ := ((E.escape 0).eventually (eventually_ge_atTop N)).exists
  refine ⟨4^k-1,4^k-1,?_⟩
  rw [he,he]
  exact ⟨hk,(common_denominator k).symm⟩

theorem Independent.fract (h : Independent a b) :
    Independent (Int.fract a) (Int.fract b) := by
  intro k m n hh
  obtain ⟨hk,hm,hn⟩ := h (k - m*⌊a⌋ - n*⌊b⌋) m n (by
    unfold Int.fract at hh
    push_cast
    linarith)
  exact ⟨by simpa [hm,hn] using hk,hm,hn⟩

/-- The simultaneous-denominator formulation for arbitrary real
representatives of the rotation parameters. Mild mixing of the flow
and absence of partial rigidity are the cited dynamical hypotheses. -/
theorem time_maps_of_common (h : Independent a b)
    (ha : BoundedQuotients (Int.fract a)) (hb : BoundedQuotients (Int.fract b))
    (hc : CommonDenominators (Int.fract a) (Int.fract b))
    (hm : MildFlow (special a b))
    (hn : ∀ c : ℝ, 0 < c → ¬ PartiallyRigidFlow (special a b) c)
    {t : ℝ} (ht : t ≠ 0) :
    IsMildlyMixing (timeMap (special a b) t).koopmanZeroRep ∧
    (timeMap (special a b) t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
    ¬ PR (timeMap (special a b) t) := by
  obtain ⟨r,s,hr,hs⟩ := common_approximations ha hb hc
  have he : special (Int.fract a) (Int.fract b) = special a b := by
    simp only [special,AddCircle.coe_fract]
  rw [← he] at hm hn ⊢
  exact time_maps h.fract r s hr hs hm hn ht

end DoubleRoof

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesSheetIndependence -/

section
noncomputable section
namespace LightMixing
open Mixing MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SignCocycle

variable {G X V : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace V]
    {T : Mixing.System G X} {W : Mixing.System G V} {c : SignCocycle T}
    {F : FactorMap c.system W}

/-- A factor disjoint from the base has every positive event represented
on almost every two-point fibre. -/
theorem hits_fibre (F : FactorMap c.system W) (hd : Mixing.Disjoint T W)
    {A : Set V} (hA : MeasurableSet A) (ha : W.measure A ≠ 0) :
    ∀ᵐ x ∂T.measure, ∃ i : Bool, F.toFun (x,i) ∈ A := by
  let I : FactorMap W W := ⟨id,MeasurePreserving.id _,fun _ ↦ rfl⟩
  have hj := hd _ (F.graph_isJoining.map c.projection I)
  have hm : Measurable (fun z ↦ (z,F.toFun z)) := measurable_id.prodMk F.preserves.measurable
  rw [Measure.map_map (c.projection.preserves.measurable.prodMap I.preserves.measurable) hm] at hj
  let D := {x | ¬ ∃ i : Bool, F.toFun (x,i) ∈ A}
  have hd' : MeasurableSet D := by
    have he : D = (⋃ i : Bool, (fun x ↦ (x,i)) ⁻¹' (F.toFun ⁻¹' A))ᶜ := by
      ext x
      simp [D]
    rw [he]
    exact (MeasurableSet.iUnion fun i ↦ measurable_prodMk_right (F.preserves.measurable hA)).compl
  have hh := congrArg (fun μ : Measure (X × V) ↦ μ (D ×ˢ A)) hj
  change (c.system.measure.map _ ) _ = _ at hh
  rw [Measure.map_apply ((c.projection.preserves.measurable.prodMap I.preserves.measurable).comp hm)
    (hd'.prod hA),Measure.prod_prod] at hh
  have hz : (fun z : X × Bool ↦ (z.1,F.toFun z)) ⁻¹' (D ×ˢ A) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    exact hz.1 ⟨z.2,hz.2⟩
  change c.system.measure ((fun z ↦ (z.1,F.toFun z)) ⁻¹' (D ×ˢ A)) = _ at hh
  rw [hz,measure_empty] at hh
  exact ae_iff.mpr ((mul_eq_zero.mp hh.symm).resolve_right ha)

theorem chosen_fibre (F : FactorMap c.system W) (hd : Mixing.Disjoint T W)
    {A : Set V} (hA : MeasurableSet A) (ha : W.measure A ≠ 0) (ha' : W.measure A < 1) :
    ∀ᵐ x ∂T.measure, ∃ i : Bool, F.toFun (x,i) ∈ A ∧ F.toFun (x,!i) ∉ A := by
  have hn : W.measure Aᶜ ≠ 0 := by
    intro hz
    have he := measure_congr (ae_eq_univ.mpr hz)
    rw [measure_univ] at he
    exact ha'.ne he
  filter_upwards [hits_fibre F hd hA ha,hits_fibre F hd hA.compl hn] with x hx hy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  refine ⟨i,hi,?_⟩
  cases i <;> cases j
  · exact (hj hi).elim
  · exact hj
  · exact hj
  · exact (hj hi).elim

theorem no_two_correlations (F : FactorMap c.system W) (hd : Mixing.Disjoint T W)
    {A : Set V} (hA : MeasurableSet A) (ha : W.measure A < 1) (g : G)
    (hp : c.system.measure (F.toFun ⁻¹' A ∩ c.system.act g ⁻¹' (F.toFun ⁻¹' A)) ≠ 0)
    (hn : c.system.measure (F.toFun ⁻¹' A ∩ c.system.act g ⁻¹' (F.toFun ⁻¹' Aᶜ)) ≠ 0) :
    False := by
  have h (B : Set V) (hB : MeasurableSet B) :
      c.system.measure (F.toFun ⁻¹' A ∩ c.system.act g ⁻¹' (F.toFun ⁻¹' B)) =
        W.measure (A ∩ W.act g ⁻¹' B) := by
    rw [← F.preserves.measure_preimage (hA.inter ((W.preserves g).measurable hB)).nullMeasurableSet,
      preimage_inter,← preimage_comp,← preimage_comp,F.equivariant]
  rw [h A hA] at hp
  rw [h _ hA.compl] at hn
  have hn' : W.measure Aᶜ ≠ 0 := fun hz ↦ ha.ne
    ((measure_congr (ae_eq_univ.mpr hz)).trans measure_univ)
  obtain ⟨x,⟨i,hi,hi'⟩,⟨j,hj,hj'⟩,k,hk⟩ :=
    ((hits_fibre F hd (hA.inter ((W.preserves g).measurable hA)) hp).and
      ((hits_fibre F hd (hA.inter ((W.preserves g).measurable hA.compl)) hn).and
        (hits_fibre F hd hA.compl hn'))).exists
  cases i <;> cases j <;> cases k <;> first | exact hk hi | exact hk hj | exact hj' hi'

end SignCocycle
end LightMixing
end
end

/-! ## LightMixing.ExamplesSheetPositive -/

section
noncomputable section
namespace LightMixing
open Mixing MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SignCocycle

variable {G X V : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace V]
    {T : Mixing.System G X} {W : Mixing.System G V} {c : SignCocycle T}
    {F : FactorMap c.system W}

theorem SheetLimit.crossing {u : Ultrafilter G} {q : Measure (X × X)}
    (h : c.SheetLimit u q) {C D : Set X} (hC : MeasurableSet C)
    (hD : MeasurableSet D) (hs : _root_.Disjoint C D) (hp : 0 < q.real (C ×ˢ D)) (i j : Bool)
    {E B : Set (X × Bool)} (hE : C ×ˢ {i} ⊆ E) (hB : D ×ˢ {j} ⊆ B) :
    ∀ᶠ g in (u : Filter G), c.system.measure (E ∩ c.system.act g ⁻¹' B) ≠ 0 := by
  have h0 : diagonalRectangle q C D = 0 := by
    have he : (C ×ˢ D) ∩ {z | z.1 = z.2} = (∅ : Set (X × X)) := by
      apply eq_empty_of_forall_notMem
      rintro z ⟨⟨hz,hz'⟩,he⟩
      exact Set.disjoint_left.mp hs hz (he.symm ▸ hz')
    rw [diagonalRectangle,he,measureReal_empty]
  have hl := c.system.tendsto_eventLimit u (hC.prod (measurableSet_singleton i))
    (hD.prod (measurableSet_singleton j))
  rw [h C D i j hC hD,h0,mul_zero,add_zero] at hl
  filter_upwards [hl.eventually (lt_mem_nhds (div_pos hp (by norm_num : (0:ℝ)<4)))] with g hg
  have hm : c.system.measure.real ((C ×ˢ {i}) ∩ c.system.act g ⁻¹' (D ×ˢ {j})) ≤
      c.system.measure.real (E ∩ c.system.act g ⁻¹' B) :=
    measureReal_mono (inter_subset_inter hE (preimage_mono hB))
  exact (ENNReal.toReal_pos_iff.mp (lt_of_lt_of_le hg hm)).1.ne'

end SignCocycle
end LightMixing
end
end

/-! ## LightMixing.ExamplesSheetSelection -/

section
noncomputable section
namespace LightMixing
open Mixing MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SignCocycle

variable {G X V : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace V]
    {T : Mixing.System G X} {W : Mixing.System G V} {c : SignCocycle T}
    {F : FactorMap c.system W}

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {H : ι → X ≃ᵐ X}

def selected (F : FactorMap c.system W) (A : Set V) (i : Bool) :=
  {x | F.toFun (x,i) ∈ A ∧ F.toFun (x,!i) ∉ A}

theorem selected_measurable (F : FactorMap c.system W) {A : Set V} (hA : MeasurableSet A)
    (i : Bool) : MeasurableSet (selected F A i) :=
  (measurable_prodMk_right (F.preserves.measurable hA)).inter
    (measurable_prodMk_right (F.preserves.measurable hA.compl))

/-- Disjoint base cells with a positive transition can be refined so the
event and its complement select fixed opposite sheets at the endpoint. -/
theorem select_cells (F : FactorMap c.system W) (hd : Mixing.Disjoint T W)
    {A : Set V} (hA : MeasurableSet A) (ha : W.measure A ≠ 0) (ha' : W.measure A < 1)
    (hw : ∀ i, 0 < w i) (hH : ∀ i, MeasurePreserving (H i) T.measure T.measure)
    {C D : Set X} (hC : MeasurableSet C) (hD : MeasurableSet D) (hs : _root_.Disjoint C D)
    (l k : ι) (hp : T.measure ((H l) ⁻¹' C ∩ (H k) ⁻¹' D) ≠ 0) :
    ∃ (U B : Set X) (v z : Bool), MeasurableSet U ∧ MeasurableSet B ∧
      _root_.Disjoint U B ∧ U ⊆ selected F A v ∧ B ⊆ selected F A z ∧
      0 < (differenceGraph T.measure w H).real (U ×ˢ B) := by
  let U := fun i ↦ C ∩ selected F A i
  let B := fun i ↦ D ∩ selected F A i
  let E := fun p : Bool × Bool ↦ H l ⁻¹' U p.1 ∩ H k ⁻¹' B p.2
  have hh : ∃ p, T.measure (E p) ≠ 0 := by
    by_contra! hn
    apply hp
    apply measure_mono_null_ae (t := ⋃ p, E p) _ (measure_iUnion_null hn)
    have hc := chosen_fibre F hd hA ha ha'
    filter_upwards [(hH l).quasiMeasurePreserving.ae hc,(hH k).quasiMeasurePreserving.ae hc]
      with x hx hy
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    exact fun hx ↦ mem_iUnion.mpr ⟨(i,j),⟨hx.1,hi⟩,hx.2,hj⟩
  obtain ⟨⟨i,j⟩,hh⟩ := hh
  have hu : MeasurableSet (U i) := hC.inter (selected_measurable F hA i)
  have hb : MeasurableSet (B j) := hD.inter (selected_measurable F hA j)
  refine ⟨U i,B j,i,j,hu,hb,hs.mono inter_subset_left inter_subset_left,inter_subset_right,
    inter_subset_right,?_⟩
  rw [differenceGraph_real hw (hu.prod hb)]
  apply Finset.sum_pos'
  · exact fun _ _ ↦ mul_nonneg (mul_pos (hw _) (hw _)).le measureReal_nonneg
  exact ⟨(l,k),Finset.mem_univ _,mul_pos (mul_pos (hw _) (hw _))
    (ENNReal.toReal_pos hh (measure_ne_top _ _))⟩

end SignCocycle
end LightMixing
end
end

/-! ## LightMixing.ExamplesSheetMild -/

section
noncomputable section
namespace LightMixing
open Mixing MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SignCocycle

variable {G X V : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace V]
    {T : Mixing.System G X} {W : Mixing.System G V} {c : SignCocycle T}
    {F : FactorMap c.system W}

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {H : ι → X ≃ᵐ X}
    [StandardBorelSpace X] [Countable G]

/-- A two-sheet extension obtained by the diagonal-kernel construction
inherits mild mixing whenever the difference kernel has mass off the
diagonal. The argument uses only the two-point fibres and the displayed
rectangle limits, without an eigenvector normalization. -/
theorem SheetLimit.mild {u : Ultrafilter G}
    (h : c.SheetLimit u (differenceGraph T.measure w H))
    (hm : IsMildlyMixing T.koopmanZeroRep)
    (hw : ∀ i, 0 < w i) (hH : ∀ i, MeasurePreserving (H i) T.measure T.measure)
    {C D : Set X} (hC : MeasurableSet C) (hD : MeasurableSet D) (hs : _root_.Disjoint C D)
    (l k : ι) (hp : T.measure ((H l) ⁻¹' C ∩ (H k) ⁻¹' D) ≠ 0) :
    IsMildlyMixing c.system.koopmanZeroRep := by
  apply (isMildlyMixing_iff_isUMixing_freeIdempotents _).mpr
  intro p hpi
  let W := c.system.generatedFactor {p}
  let F := c.system.generatedFactorMap {p}
  have hW := W.ultrafilterOperator_eq_one_of_generated_idempotent p hpi.2 (lemma8 c.system {p})
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (Lp ℂ 2 W.measure) :=
    F.pullback.isometry.isEmbedding.secondCountableTopology
  have hr := isRigidRepresentation_of_ultrafilterOperator_eq_one W.koopmanRep p hpi.1 hW
  have hd := disjoint_rigid_of_mildlyMixing T W hm hr
  by_contra hn
  have hnMix : ¬ c.system.IsUMixing {p} := fun h ↦ hn (h p (mem_singleton p))
  obtain ⟨A,hA,h0,h1⟩ := c.system.generatedFactor_nontrivial_of_not_isUMixing hnMix
  obtain ⟨U,B,v,z,hu,hb,hdis,hv,hz,hpos⟩ :=
    select_cells F hd hA h0.ne' h1 hw hH hC hD hs l k hp
  have hv' : U ×ˢ {v} ⊆ F.toFun ⁻¹' A := by
    rintro ⟨x,i⟩ ⟨hx,hi⟩
    change i = v at hi
    subst i
    exact (hv hx).1
  have hz' : B ×ˢ {z} ⊆ F.toFun ⁻¹' A := by
    rintro ⟨x,i⟩ ⟨hx,hi⟩
    change i = z at hi
    subst i
    exact (hz hx).1
  have hn' : B ×ˢ {!z} ⊆ F.toFun ⁻¹' Aᶜ := by
    rintro ⟨x,i⟩ ⟨hx,hi⟩
    change i = !z at hi
    subst i
    exact (hz hx).2
  obtain ⟨g,hg,hg'⟩ := ((h.crossing hu hb hdis hpos v z hv' hz').and
    (h.crossing hu hb hdis hpos v (!z) hv' hn')).exists
  exact no_two_correlations F hd hA h1 g hg hg'

end SignCocycle
end LightMixing
end
end
