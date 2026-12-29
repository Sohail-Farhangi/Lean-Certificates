module

public import LightMixing.BernoulliProducts
public import LightMixing.MildExample
public import LightMixing.NoFiniteExtension
public import LightMixing.ReplacementJoining
public import LightMixing.TwoPointExtensions
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mixing.FMZDisintegration
public import Mixing.FMZRepresentations

@[expose] public section

/-! ## LightMixing.RankFieldCharacter -/

/-! # Exact vanishing on individual character cylinders -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits

variable {r : Alphabet}


def editor (a : ℤ) (c : r.F) : K r ≃ᵐ K r where
  toFun := refresh a c
  invFun := refresh a (-c)
  left_inv := refresh_reverse a c
  right_inv := by intro x; simpa only [neg_neg] using refresh_reverse a (-c) x
  measurable_toFun := (refresh_preserves _ _).measurable
  measurable_invFun := (refresh_preserves _ _).measurable

/-- The second-coordinate law may be arbitrary. In particular one may
take the uniform probability on the finite additive group. -/
theorem character_cancel {m : ℕ} {a : ℤ} (ha : r.q ^ m ≤ a.natAbs)
    (ν : Measure r.F) [IsProbabilityMeasure ν]
    (χ : r.F → ℂ) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (hne : ∃ c, χ c ≠ 1)
    (f g : K r → ℂ)
    (hf : ∀ x y, res x m = res y m → f x = f y)
    (hg : ∀ x y, res x m = res y m → g x = g y) :
    (∫ z, star (f z.1 * χ z.2) *
      (g (embed r a + z.1) * χ (jump a z.1 + z.2)) ∂(law r).prod ν) = 0 := by
  obtain ⟨c,hc⟩ := hne
  let J := (editor a c).prodCongr (MeasurableEquiv.refl r.F)
  have hp : MeasurePreserving J ((law r).prod ν) ((law r).prod ν) :=
    (refresh_preserves a c).prod (MeasurePreserving.id _)
  let F := fun z : K r × r.F ↦ star (f z.1 * χ z.2) *
    (g (embed r a + z.1) * χ (jump a z.1 + z.2))
  have he : F ∘ J =ᵐ[(law r).prod ν] fun z ↦ χ c * F z := by
    filter_upwards [(measurePreserving_fst (μ := law r) (ν := ν)).quasiMeasurePreserving.ae
      ae_regular] with z hz
    obtain ⟨h₁,h₂⟩ := refresh_spec (x := z.1) hz ((size_eq_pow r m).le.trans ha) c
    change star (f (refresh a c z.1) * χ z.2) * (g (embed r a + refresh a c z.1) *
      χ (jump a (refresh a c z.1) + z.2)) = χ c * F z
    rw [hf _ _ h₁,hg _ _ (shift_res_pred a h₁),h₂,add_comm (jump a z.1) c,
      add_assoc,hχ c]
    unfold F
    ring
  have H := (hp.integral_comp' F).symm.trans (integral_congr_ae he)
  rw [integral_const_mul] at H
  by_contra h
  exact hc (mul_right_cancel₀ h (H.symm.trans (one_mul _).symm))

end LightMixing.FieldDigits
end
end

/-! ## LightMixing.RankFieldSkew -/

/-! # The skew product and its invariant probability -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]

variable (r : I → Alphabet)

def colours : Measure (Colour r) := addHaarMeasure (wholeCompact (Colour r))

instance : IsProbabilityMeasure (colours r) := ⟨addHaarMeasure_self (K₀ := wholeCompact (Colour r))⟩

instance : (colours r).IsAddHaarMeasure := by unfold colours; infer_instance

def mass : Measure (Space r) := (law r).prod (colours r)

instance : IsProbabilityMeasure (mass r) := by unfold mass; infer_instance

variable {r}

def skew (a : ℤ) (z : Space r) : Space r :=
  (embed r a + z.1, jump a z.1 + z.2)

theorem skew_preserves (a : ℤ) : MeasurePreserving (skew a) (mass r) (mass r) := by
  have h : Measurable (skew (r := r) a) :=
    (measurable_const.add measurable_fst).prodMk (((jump_meas a).comp measurable_fst).add measurable_snd)
  refine ⟨h,?_⟩
  apply Measure.ext_prod
  intro A B hA hB
  let P := fun x : K r ↦ embed r a + x
  have hp : MeasurePreserving P (law r) (law r) := base_left _ _
  rw [Measure.map_apply h (hA.prod hB)]
  calc
    _ = mass r ((P ⁻¹' A) ×ˢ B) := by
      rw [mass,Measure.prod_apply (h (hA.prod hB)),Measure.prod_apply ((hp.measurable hA).prod hB)]
      apply lintegral_congr_ae
      apply Eventually.of_forall
      intro x
      change colours r (Prod.mk x ⁻¹' skew a ⁻¹' (A ×ˢ B)) = _
      by_cases hx : embed r a + x ∈ A
      · have he : Prod.mk x ⁻¹' skew a ⁻¹' (A ×ˢ B) = (jump a x + ·) ⁻¹' B := by
          ext; simp [skew,hx]
        rw [he,(measurePreserving_add_left (colours r) _).measure_preimage hB.nullMeasurableSet]
        simp [Set.preimage,P,hx]
      · simp [Set.preimage,skew,P,hx]
    _ = _ := by
      rw [mass,Measure.prod_prod,Measure.prod_prod,hp.measure_preimage hA.nullMeasurableSet]

def system (r : I → Alphabet) : Mixing.System Z (Space r) where
  measure := mass r
  probability := inferInstance
  act g := skew g.toAdd
  act_one := by funext z; simp [skew,jump_zero]
  act_mul := by intro g k; funext z; simp [skew,jump_add,add_assoc]
  preserves g := skew_preserves _

def projection (r : I → Alphabet) : FactorMap (system r) (odometer r) :=
  ⟨Prod.fst,measurePreserving_fst,fun _ ↦ rfl⟩

def translate (k : K r) (c : Colour r) : Space r ≃ᵐ Space r :=
  (MeasurableEquiv.addLeft k).prodCongr (MeasurableEquiv.addLeft c)

theorem translate_preserves (k : K r) (c : Colour r) :
    MeasurePreserving (translate k c) (mass r) (mass r) :=
  (base_left _ _).prod (measurePreserving_add_left _ _)

theorem fibre_atom (v : Colour r) : colours r {v} = (order r : ℝ≥0∞)⁻¹ := by
  have h : (∑ c : Colour r, colours r {v}) = 1 := by
    have he (c : Colour r) : colours r {v} = colours r {c} :=
      (addHaar_singleton _ _).trans (addHaar_singleton _ _).symm
    have hm := measure_iUnion (μ := colours r) (f := fun c : Colour r ↦ ({c} : Set (Colour r)))
      (fun i j h ↦ disjoint_singleton.mpr h) (fun _ ↦ measurableSet_singleton _)
    rw [tsum_fintype] at hm
    rw [Finset.sum_congr rfl (fun c _ ↦ he c),← hm]
    rw [show (⋃ c : Colour r, ({c} : Set (Colour r))) = univ by ext; simp,measure_univ]
  have hr : (order r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne (order r))
  simp only [Finset.sum_const,Finset.card_univ,card r,nsmul_eq_mul] at h
  rw [← one_mul (colours r {v}),← ENNReal.inv_mul_cancel hr (by simp),mul_assoc,h,mul_one]

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.RankFieldProjection -/

/-! # The orthogonal projection onto the base of the field extension -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]


variable {r : I → Alphabet}

abbrev L2 (r : I → Alphabet) := Lp ℂ 2 (mass r)

def lift (g : Lp ℂ 2 (law r)) : L2 r := (projection r).pullback g

def shift (k : K r) (c : Colour r) : L2 r →ₗᵢ[ℂ] L2 r :=
  Lp.compMeasurePreservingₗᵢ ℂ (translate k c) (translate_preserves k c)

def average (f : L2 r) : L2 r :=
  ∑ c : Colour r, (order r : ℝ)⁻¹ • shift 0 c f

def fibreMean (f : L2 r) (x : K r) : ℂ :=
  ∑ c : Colour r, (order r : ℝ)⁻¹ • f (x,c)

theorem mean_meas (f : L2 r) : Measurable (fibreMean f) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_const (a := (order r : ℝ)⁻¹)).smul
    ((Lp.stronglyMeasurable f).measurable.comp (measurable_id.prodMk measurable_const))

theorem average_apply (f : L2 r) :
    ⇑(average f) =ᵐ[mass r] fibreMean f ∘ Prod.fst := by
  let U := fun c : Colour r ↦ (order r : ℝ)⁻¹ • shift 0 c f
  have he (c : Colour r) : ⇑(U c) =ᵐ[mass r] fun z ↦ (order r : ℝ)⁻¹ • f (z.1,c+z.2) := by
    filter_upwards [Lp.coeFn_smul (order r : ℝ)⁻¹ (shift 0 c f),
      Lp.coeFn_compMeasurePreserving f (translate_preserves 0 c)] with z h₁ h₂
    change (shift 0 c f) z = f (0 + z.1,c + z.2) at h₂
    unfold U
    rw [h₁,Pi.smul_apply,h₂,zero_add]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ U,ae_all_iff.mpr he] with z hz hh
  change (∑ i, U i) z = _
  rw [hz,Finset.sum_apply]
  exact Fintype.sum_equiv (Equiv.addRight z.2) _ _ (fun i ↦ hh i)

theorem average_pullback (f : L2 r) :
    ∃ g : Lp ℂ 2 (law r), lift g = average f := by
  have hm : MemLp (fibreMean f) 2 (law r) := by
    have h : MeasurePreserving Prod.fst (mass r) (law r) := (projection r).preserves
    rw [← h.map_eq,memLp_map_measure_iff (mean_meas f).aestronglyMeasurable
      h.measurable.aemeasurable]
    exact (Lp.memLp _).ae_eq (average_apply f)
  refine ⟨hm.toLp _,?_⟩
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ (projection r).preserves).trans
    (((projection r).preserves.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp).trans
      (average_apply f).symm)

theorem shift_pullback (g : Lp ℂ 2 (law r)) (c : Colour r) :
    shift 0 c (lift g) = lift g := by
  apply Lp.ext
  have h : ⇑(lift g) =ᵐ[mass r] g ∘ Prod.fst :=
    Lp.coeFn_compMeasurePreserving g (projection r).preserves
  refine (Lp.coeFn_compMeasurePreserving _ (translate_preserves 0 c)).trans ?_
  refine ((translate_preserves 0 c).quasiMeasurePreserving.ae_eq_comp h).trans ?_
  apply EventuallyEq.trans _ h.symm
  exact Eventually.of_forall fun z ↦ congrArg g (zero_add z.1)

theorem weight_total (r : I → Alphabet) : (∑ _ : Colour r, (order r : ℝ)⁻¹) = 1 := by
  have hr : (order r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (order r)
  rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,mul_inv_cancel₀ hr]

theorem average_base (g : Lp ℂ 2 (law r)) :
    average (lift g) = lift g := by
  simp_rw [average,shift_pullback]
  rw [← Finset.sum_smul (f := fun _ : Colour r ↦ (order r : ℝ)⁻¹),weight_total,one_smul]

theorem average_inner (g : Lp ℂ 2 (law r)) (f : L2 r) :
    inner ℂ (lift g) (average f) =
      inner ℂ (lift g) f := by
  have hh (c : Colour r) :
      inner ℂ (lift g) (shift 0 c f) =
        inner ℂ (lift g) f := by
    simpa only [shift_pullback] using (shift 0 c).inner_map_map (lift g) f
  rw [average,inner_sum]
  simp_rw [inner_smul_right_eq_smul,hh]
  rw [← Finset.sum_smul (f := fun _ : Colour r ↦ (order r : ℝ)⁻¹),weight_total,one_smul]

theorem average_zero (f : L2 r)
    (h : ∀ g : Lp ℂ 2 (law r), inner ℂ (lift g) f = 0) :
    average f = 0 := by
  obtain ⟨g,hg⟩ := average_pullback f
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  exact (congrArg (fun z ↦ inner ℂ z (average f)) hg.symm).trans
    ((average_inner g f).trans (h g))

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.RankFieldCondExp -/

/-! # Identification of the fibre average with conditional expectation -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]


variable {r : I → Alphabet}

abbrev baseSigma (r : I → Alphabet) : MeasurableSpace (Space r) :=
  MeasurableSpace.comap Prod.fst inferInstance

theorem average_setIntegral (f : L2 r) (A : Set (K r)) (hA : MeasurableSet A) :
    (∫ z in Prod.fst ⁻¹' A, average f z ∂mass r) =
      ∫ z in Prod.fst ⁻¹' A, f z ∂mass r := by
  have h := average_inner (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ)) f
  have hp : MeasurePreserving Prod.fst (mass r) (law r) := (projection r).preserves
  have he : lift (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ)) =
      Lp.compMeasurePreserving Prod.fst hp (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℂ)) := rfl
  rw [he,Lp.indicatorConstLp_compMeasurePreserving,MeasureTheory.L2.inner_indicatorConstLp_one,
    MeasureTheory.L2.inner_indicatorConstLp_one] at h
  exact h

theorem average_condExp (f : L2 r) :
    ⇑(average f) =ᵐ[mass r] MeasureTheory.condExp (baseSigma r) (mass r) ⇑f := by
  have hle : baseSigma r ≤ (inferInstance : MeasurableSpace (Space r)) :=
    measurable_iff_comap_le.mp measurable_fst
  have hint (v : L2 r) : Integrable v (mass r) := (Lp.memLp v).integrable (by norm_num)
  apply ae_eq_condExp_of_forall_setIntegral_eq hle (hint f)
    (fun _ _ _ ↦ (hint (average f)).integrableOn)
  · rintro _ ⟨A,hA,rfl⟩ _
    exact average_setIntegral _ _ hA
  · have hf : Measurable[baseSigma r] (fibreMean f ∘ Prod.fst) :=
      fun _ h ↦ ⟨_,mean_meas f h,rfl⟩
    exact hf.aestronglyMeasurable.congr (average_apply f).symm

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.ExamplesFlowCountable -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {X ι : Type*} [MeasurableSpace X]

/-- Select countably many members whose union covers every individual
member up to a null set.  The uncountable union need not be measurable. -/
theorem countable_essential_cover (μ : Measure X) [IsFiniteMeasure μ]
    (U : ι → Set X) (hU : ∀ i, MeasurableSet (U i)) :
    ∃ c : Set ι, c.Countable ∧ ∀ i, μ (U i \ ⋃ j ∈ c, U j) = 0 := by
  classical
  let V := fun c : Set ι ↦ ⋃ j ∈ c, U j
  let L := {r | ∃ c : Set ι, c.Countable ∧ r = μ (V c)}
  have hn : L.Nonempty := ⟨_,∅,Set.countable_empty,rfl⟩
  obtain ⟨r,_,hr,hr'⟩ := exists_seq_tendsto_sSup hn (OrderTop.bddAbove L)
  choose c hc he using hr'
  let d := ⋃ n, c n
  have hd : d.Countable := Set.countable_iUnion hc
  have hm : MeasurableSet (V d) := MeasurableSet.biUnion hd fun i _ ↦ hU i
  have hmax : sSup L ≤ μ (V d) := by
    refine le_of_tendsto hr (Eventually.of_forall fun n ↦ ?_)
    rw [he n]
    apply measure_mono
    exact iUnion₂_mono' fun i hi ↦ ⟨i,mem_iUnion.mpr ⟨n,hi⟩,Subset.rfl⟩
  refine ⟨d,hd,fun i ↦ ?_⟩
  have hu : μ (U i ∪ V d) ≤ μ (V d) := by
    refine le_trans ?_ hmax
    apply le_sSup
    refine ⟨insert i d,hd.insert _,?_⟩
    simp [V]
  have hs : U i \ V d = (U i ∪ V d) \ V d := by ext; simp
  change μ (U i \ V d) = 0
  rw [hs,measure_sdiff subset_union_right hm.nullMeasurableSet (measure_ne_top _ _),
    tsub_eq_zero_of_le hu]
variable {Z : Type*} [MeasurableSpace Z]

theorem product_of_vertical_restriction (μ : Measure (X × Z)) [IsProbabilityMeasure μ]
    {E : Set (X × Z)} (f : Z → Z) (hf : Ergodic f μ.snd)
    (hv : MeasurePreserving (Prod.map (id : X → X) f) (μ.restrict E) (μ.restrict E)) :
    μ.restrict E = (μ.restrict E).fst.prod μ.snd := by
  apply Measure.ext_prod
  intro A B hA hB
  let D := (Prod.fst : X × Z → X) ⁻¹' A
  let ν := (μ.restrict E).restrict D
  have hd : MeasurableSet D := measurable_fst hA
  have hp : MeasurePreserving (Prod.map (id : X → X) f) ν ν := hv.restrict_preimage hd
  have hi : MeasurePreserving f ν.snd ν.snd := by
    refine ⟨hf.measurable,?_⟩
    change (ν.map Prod.snd).map f = ν.map Prod.snd
    rw [Measure.map_map hf.measurable measurable_snd]
    have hx := congrArg (fun ρ : Measure (X × Z) ↦ ρ.map Prod.snd) hp.map_eq
    rw [Measure.map_map measurable_snd hp.measurable] at hx
    exact hx
  have hac : ν.snd ≪ μ.snd :=
    Measure.absolutelyContinuous_of_le (Measure.snd_mono
      (Measure.restrict_le_self.trans Measure.restrict_le_self))
  obtain ⟨c,hc⟩ := hf.eq_smul_of_absolutelyContinuous hi hac
  have hca : c = (μ.restrict E).fst A := by
    have hu := congrArg (fun ρ : Measure Z ↦ ρ univ) hc
    rw [Measure.snd_univ, Measure.smul_apply,smul_eq_mul,measure_univ (μ := μ.snd),mul_one] at hu
    rw [Measure.fst_apply hA]
    exact hu.symm.trans (Measure.restrict_apply_univ _)
  have hu := congrArg (fun ρ : Measure Z ↦ ρ B) hc
  rw [Measure.snd_apply hB,Measure.smul_apply,smul_eq_mul,hca] at hu
  unfold ν at hu
  rw [Measure.restrict_apply (measurable_snd hB),inter_comm] at hu
  rw [Measure.prod_prod]
  exact hu

/-- The strict positive Hahn set for a law versus the product contains
no positive-measure piece invariant under a nonzero vertical displacement. -/
theorem no_vertical_collision (μ : Measure (X × Z)) [IsProbabilityMeasure μ]
    {E : Set (X × Z)} (he : MeasurableSet E) (hp : μ.fst.prod μ.snd E < μ E)
    (u v : Z ≃ᵐ Z) (herg : Ergodic (u.symm ∘ v) μ.snd) :
    (μ.restrict E).map (Prod.map (id : X → X) u) ≠
      (μ.restrict E).map (Prod.map id v) := by
  intro h
  have hm : Measurable (Prod.map (id : X → X) u) := measurable_id.prodMap u.measurable
  have hmi : Measurable (Prod.map (id : X → X) u.symm) := measurable_id.prodMap u.symm.measurable
  have hn : Measurable (Prod.map (id : X → X) v) := measurable_id.prodMap v.measurable
  have henv : MeasurePreserving (Prod.map (id : X → X) (u.symm ∘ v))
      (μ.restrict E) (μ.restrict E) := by
    refine ⟨hmi.comp hn,?_⟩
    change (μ.restrict E).map ((Prod.map id u.symm) ∘ (Prod.map id v)) = _
    have hi : (Prod.map (id : X → X) u.symm) ∘ (Prod.map id u) = id := by
      funext w; rcases w with ⟨x,z⟩; simp
    rw [← Measure.map_map hmi hn,← h,Measure.map_map hmi hm,hi,Measure.map_id]
  have hle : μ.restrict E ≤ μ.fst.prod μ.snd :=
    le_trans (le_of_eq (product_of_vertical_restriction μ _ herg henv))
      (Measure.prod_mono (Measure.fst_mono Measure.restrict_le_self) le_rfl)
  apply hp.not_ge
  simpa [Measure.restrict_apply he] using hle E

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowSeparate -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G X : Type*} [Group G] [Countable G] [MeasurableSpace X]

/-- If two commuting symmetries move every positive invariant piece
of E to distinct measures, a countable family of invariant events
distinguishes the two images of almost every point of E. -/
theorem separate_on (S : Mixing.System G X) (u v : X → X)
    (hu : Measurable u) (hv : Measurable v)
    (cu : ∀ g, u ∘ S.act g = S.act g ∘ u) (cv : ∀ g, v ∘ S.act g = S.act g ∘ v)
    {E : Set X} (he : FixedEvent S E)
    (hneq : ∀ B ⊆ E, FixedEvent S B → S.measure B ≠ 0 →
      (S.measure.restrict B).map u ≠ (S.measure.restrict B).map v) :
    ∃ c : Set (Set X), c.Countable ∧ (∀ A ∈ c, FixedEvent S A) ∧
      ∀ᵐ x ∂S.measure, x ∈ E → ∃ A ∈ c, u x ∈ A ∧ v x ∉ A := by
  classical
  let I := {A : Set X // FixedEvent S A}
  let D (A : I) := u ⁻¹' A.1 \ v ⁻¹' A.1
  have hd (A : I) : MeasurableSet (D A) :=
    (hu A.2.1).diff (hv A.2.1)
  obtain ⟨d,hc,hd'⟩ := countable_essential_cover S.measure D hd
  let M := ⋃ A ∈ d, D A
  let B := E \ M
  have hm : FixedEvent S M := by
    refine ⟨MeasurableSet.biUnion hc (fun A _ ↦ hd A),?_⟩
    intro g
    have hx (A : I) : S.act g ⁻¹' D A = D A := by
      rw [show D A = u ⁻¹' A.1 \ v ⁻¹' A.1 from rfl,preimage_sdiff,← preimage_comp,← preimage_comp,
        cu,cv,preimage_comp,preimage_comp,A.2.2]
    simp only [M,preimage_iUnion,hx]
  have hb : FixedEvent S B := ⟨he.1.diff hm.1, fun g ↦ by
    rw [show B = E \ M from rfl,preimage_sdiff,he.2,hm.2]⟩
  have hz : S.measure B = 0 := by
    by_contra hn
    let μ := S.measure.restrict B
    have hp (g : G) : MeasurePreserving (S.act g) μ μ := by
      have h := (S.preserves g).restrict_preimage hb.1
      rwa [hb.2] at h
    have ht (w : X → X) (hw : Measurable w)
        (cw : ∀ g, w ∘ S.act g = S.act g ∘ w) (g : G) :
        MeasurePreserving (S.act g) (μ.map w) (μ.map w) := by
      refine ⟨(S.preserves g).measurable,?_⟩
      rw [Measure.map_map (S.preserves g).measurable hw,← cw,
        ← Measure.map_map hw (S.preserves g).measurable,(hp g).map_eq]
    obtain ⟨A,hA,ha',ha⟩ := invariant_strict_set S (μ.map u) (μ.map v) (ht u hu cu) (ht v hv cv)
      (by rw [Measure.map_apply hu .univ,Measure.map_apply hv .univ]; simp)
      (hneq B sdiff_subset hb hn)
    have hle : μ.map u A ≤ μ.map v A := by
      rw [Measure.map_apply hu hA.1,Measure.map_apply hv hA.1]
      apply measure_mono_ae
      apply (ae_restrict_iff' hb.1).mpr
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hd' ⟨A,hA⟩)] with x hx
      intro hxb hxu
      by_contra hxv
      exact hx ⟨⟨hxu,hxv⟩,hxb.2⟩
    exact (ha A Subset.rfl hA.1 ha').not_ge hle
  refine ⟨Subtype.val '' d,hc.image _,?_,?_⟩
  · rintro _ ⟨A,_,rfl⟩
    exact A.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
  intro hxe
  have hxm : x ∈ M := Classical.byContradiction fun h ↦ hx ⟨hxe,h⟩
  obtain ⟨A,hA,ht⟩ := mem_iUnion₂.mp hxm
  exact ⟨A.1,⟨A,hA,rfl⟩,ht⟩

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowLabels -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G W Z : Type*} [Group G] [Countable G] [MeasurableSpace W] [MeasurableSpace Z]

/-- A nonproduct invariant joining has a positive set on which the
vertical translates have pairwise distinct invariant names. -/
theorem distinct_names (S : Mixing.System G (W × Z))
    (hprod : ∀ g, MeasurePreserving (S.act g) (S.measure.fst.prod S.measure.snd)
      (S.measure.fst.prod S.measure.snd))
    (hne : S.measure ≠ S.measure.fst.prod S.measure.snd)
    (F : ℕ → Z ≃ᵐ Z)
    (hcomm : ∀ i g, Prod.map (id : W → W) (F i) ∘ S.act g =
      S.act g ∘ Prod.map id (F i))
    (herg : ∀ i j, i ≠ j → Ergodic ((F i).symm ∘ F j) S.measure.snd) :
    ∃ (E : Set (W × Z)) (c : Set (Set (W × Z))) (L : W × Z → c → Bool),
      MeasurableSet E ∧ S.measure E ≠ 0 ∧ c.Countable ∧ Measurable L ∧
      (∀ g, L ∘ S.act g = L) ∧
      ∀ᵐ x ∂S.measure, x ∈ E →
        Function.Injective (fun i ↦ L (Prod.map id (F i) x)) := by
  classical
  let u (i : ℕ) := Prod.map (id : W → W) (F i)
  have hm (i : ℕ) : Measurable (u i) := measurable_id.prodMap (F i).measurable
  obtain ⟨E,he,hn,hstrict⟩ := invariant_strict_set S _ _ S.preserves hprod
    (by rw [measure_univ,measure_univ]) hne
  have h (i j : ℕ) : ∃ d : Set (Set (W × Z)), d.Countable ∧
      (∀ A ∈ d, FixedEvent S A) ∧ ∀ᵐ x ∂S.measure, x ∈ E → i ≠ j →
        ∃ A ∈ d, u i x ∈ A ∧ u j x ∉ A := by
    by_cases hij : i = j
    · exact ⟨∅,Set.countable_empty,by simp,Eventually.of_forall fun _ _ e ↦ (e hij).elim⟩
    obtain ⟨d,hd,hf,hs⟩ := separate_on S (u i) (u j) (hm i) (hm j)
      (hcomm i) (hcomm j) he (fun B hb hf hp ↦
        no_vertical_collision S.measure hf.1 (hstrict B hb hf.1 hp) _ _ (herg i j hij))
    exact ⟨d,hd,hf,hs.mono fun _ h' hx _ ↦ h' hx⟩
  choose d hd hf hs using h
  let c := ⋃ i, ⋃ j, d i j
  have hc : c.Countable := Set.countable_iUnion fun i ↦ Set.countable_iUnion (hd i)
  have hfix (A : c) : FixedEvent S A.1 := by
    obtain ⟨i,j,hA⟩ := mem_iUnion₂.mp A.2
    exact hf i j _ hA
  let L : W × Z → c → Bool := fun x A ↦ decide (x ∈ A.1)
  refine ⟨E,c,L,he.1,hn,hc,?_,?_,?_⟩
  · apply Measurable.of_eval
    intro A
    apply measurable_to_bool
    simpa [L,Set.preimage] using (hfix A).1
  · intro g
    funext x A
    have hx : S.act g x ∈ A.1 ↔ x ∈ A.1 := by
      change x ∈ S.act g ⁻¹' A.1 ↔ _
      rw [(hfix A).2]
    simp only [Function.comp_apply,L,hx]
  · have hall := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hs i)
    filter_upwards [hall] with x hx
    intro hxe i j heq
    by_contra hij
    obtain ⟨A,hA,h1,h2⟩ := hx i j hxe hij
    have ha : A ∈ c := mem_iUnion₂.mpr ⟨i,j,hA⟩
    have he := congrFun heq ⟨A,ha⟩
    change decide (u i x ∈ A) = decide (u j x ∈ A) at he
    simp [h1,h2] at he

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesComponents -/

/-! # Partial rigidity on components, finite partitions

For each finite observable and each tail of the partial-rigidity sequence,
the set of components with uniformly small return probability on this tail
is null. This direct argument avoids invoking reverse Fatou separately. -/

section
noncomputable section

namespace LightMixing.Components

open Mixing Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped Topology ENNReal ProbabilityTheory

variable {G X I Y : Type*} [CommGroup G] [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (S : Mixing.System G X)

def sameCell (P : X → I) (g : G) : Set X := {x | P x = P (S.act g x)}

theorem sameCell_measurable {P : X → I} (hP : Measurable P) (g : G) :
    MeasurableSet (sameCell S P g) :=
  measurableSet_eq_fun hP (hP.comp (S.preserves g).measurable)

def Returns (g : ℕ → G) (a : ℝ) : Prop :=
  ∀ A : Set X, MeasurableSet A →
    a * S.measure.real A ≤ liminf (fun n ↦ S.measure.real (A ∩ S.act (g n) ⁻¹' A)) atTop

theorem eventual_return {g : ℕ → G} {a : ℝ} (ha : 0 < a) (hr : Returns S g a)
    {A : Set X} (hA : MeasurableSet A) :
    ∀ᶠ n in atTop, a/2 * S.measure.real A ≤ S.measure.real (A ∩ S.act (g n) ⁻¹' A) := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := S.measure) (s := A)) with h|h
  · rw [← h,mul_zero]
    exact Eventually.of_forall fun _ ↦ measureReal_nonneg
  have hlt := mul_lt_mul_of_pos_right (show a/2 < a by linarith) h
  exact (eventually_lt_of_lt_liminf (hlt.trans_le (hr A hA))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ measureReal_nonneg))).mono
    fun _ h' ↦ h'.le

theorem eventual_sameCell {g : ℕ → G} {a : ℝ} (ha : 0 < a) (hr : Returns S g a)
    {P : X → I} (hP : Measurable P) {A : Set X} (hA : MeasurableSet A) :
    ∀ᶠ n in atTop, a/2 * S.measure.real A ≤ S.measure.real (A ∩ sameCell S P (g n)) := by
  classical
  let C (i : I) := A ∩ P ⁻¹' {i}
  have hC (i : I) : MeasurableSet (C i) := hA.inter (hP (measurableSet_singleton _))
  have hd (i j : I) (hij : i ≠ j) : _root_.Disjoint (C i) (C j) := by
    rw [Set.disjoint_left]
    exact fun x hi hj ↦ hij ((show P x = i from hi.2).symm.trans hj.2)
  have he : S.measure.real A = ∑ i, S.measure.real (C i) := by
    rw [← measureReal_iUnion_fintype (fun i j h ↦ hd i j h) hC,
      show (⋃ i, C i) = A by ext; simp [C]]
  filter_upwards [eventually_all.mpr fun i ↦ eventual_return S ha hr (hC i)] with n hn
  let B (i : I) := C i ∩ S.act (g n) ⁻¹' C i
  have hB (i : I) : MeasurableSet (B i) :=
    (hC i).inter ((S.preserves _).measurable (hC i))
  have hsub : (⋃ i, B i) ⊆ A ∩ sameCell S P (g n) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨hi.1.1,(show P x = i from hi.1.2).trans (show P (S.act (g n) x) = i from hi.2.2).symm⟩
  rw [he,Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ hn i).trans ?_
  have hb := measureReal_mono (μ := S.measure) hsub
  rw [measureReal_iUnion_fintype
    (fun i j h ↦ (hd i j h).mono inter_subset_left inter_subset_left) hB] at hb
  exact hb

variable {S} [StandardBorelSpace X] [Nonempty X]
    {R : Mixing.System G Y} (F : FactorMap S R)

/-- Localize a pointwise bound on component probabilities. -/
theorem localized_bound {E : Set Y} (hE : MeasurableSet E)
    {A : Set X} (hA : MeasurableSet A) {b : ℝ} (hb : 0 ≤ b)
    (hle : ∀ y ∈ E, (F.conditionalKernel y).real A ≤ b) :
    S.measure.real (F.toFun ⁻¹' E ∩ A) ≤ b * R.measure.real E := by
  have he : S.measure (F.toFun ⁻¹' E ∩ A) =
      ∫⁻ y in E, F.conditionalKernel y A ∂R.measure := by
    rw [← Measure.compProd_apply_prod hE hA,F.compProd_conditionalKernel,coordinateGraph,
      Measure.map_apply (show Measurable (fun x ↦ (F.toFun x,x)) from
        F.preserves.measurable.prodMk measurable_id) (hE.prod hA)]
    rfl
  have h : (∫⁻ y in E, F.conditionalKernel y A ∂R.measure) ≤
      ∫⁻ _ in E, ENNReal.ofReal b ∂R.measure := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hE] with y hy
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).mpr (hle y hy)
  rw [setLIntegral_const] at h
  rw [Measure.real,he]
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top R.measure E)) h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb] at ht

theorem component_returns {g : ℕ → G} {a : ℝ} (ha : 0 < a) (hr : Returns S g a)
    {P : X → I} (hP : Measurable P) :
    ∀ᵐ y ∂R.measure, ∀ N : ℕ, ∃ j ≥ N,
      a/4 < (F.conditionalKernel y).real (sameCell S P (g j)) := by
  rw [ae_all_iff]
  intro N
  let A (j : ℕ) := sameCell S P (g j)
  have hA (j : ℕ) : MeasurableSet (A j) := sameCell_measurable S hP _
  let E := {y | ∀ j ≥ N, (F.conditionalKernel y).real (A j) ≤ a/4}
  have hE : MeasurableSet E := by
    simp only [E,ofPred_forall]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (F.conditionalKernel.measurable_coe (hA j)).ennreal_toReal
      measurable_const
  have hn : R.measure E = 0 := by
    obtain ⟨j,hj,hb⟩ := ((eventually_ge_atTop N).and
      (eventual_sameCell S ha hr hP (F.preserves.measurable hE))).exists
    rw [F.preserves.measureReal_preimage hE.nullMeasurableSet] at hb
    have hh := hb.trans (localized_bound F hE (hA j) (by positivity : 0 ≤ a/4)
      (fun y hy ↦ hy j hj))
    by_contra hne
    have hm := ENNReal.toReal_pos hne (measure_ne_top R.measure E)
    exact (mul_lt_mul_of_pos_right (show a/4 < a/2 by linarith) hm).not_ge hh
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with y hy
  by_contra! hf
  exact hy hf

end LightMixing.Components
end
end

/-! ## LightMixing.ExamplesDiagonal -/

/-! # The diagonal in an ergodic self-joining -/

section
noncomputable section

namespace LightMixing.Components

open Mixing Filter MeasureTheory Set
open scoped ENNReal

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableEq X]
    {S : Mixing.System G X} {q : Measure (X × X)}

/-- The diagonal component of any self-joining of an ergodic system has
marginal equal to the diagonal mass times the original probability. -/
theorem diagonal_marginal (he : S.IsErgodic) (hq : IsJoining S S q) :
    (q.restrict (diagonal X)).fst = q (diagonal X) • S.measure := by
  have : IsProbabilityMeasure q := hq.probability
  have hd : MeasurableSet (diagonal X) := measurableSet_eq_fun measurable_fst measurable_snd
  let r := q.restrict (diagonal X)
  have hr : r.fst ≤ S.measure := by
    have hs : q.fst = S.measure := hq.fst.map_eq
    exact (Measure.fst_mono Measure.restrict_le_self).trans hs.le
  have hu : r.fst univ = q (diagonal X) := by
    rw [Measure.fst_univ]
    exact Measure.restrict_apply_univ _
  rw [← hu]
  apply Mixing.System.eq_smul_of_invariant_absolutelyContinuous he _ _ (Measure.absolutelyContinuous_of_le hr)
  intro g
  have hg : Function.Injective (S.act g) := by
    have hl : S.act g⁻¹ ∘ S.act g = id := by rw [← S.act_mul, inv_mul_cancel, S.act_one]
    exact Function.LeftInverse.injective (fun x ↦ congrFun hl x)
  have hd' : S.prodAct S g ⁻¹' (diagonal X) = diagonal X := by
    ext z
    exact hg.eq_iff
  have hpres : MeasurePreserving (S.prodAct S g) r r := by
    have h := (hq.invariant g).restrict_preimage hd
    rwa [hd'] at h
  refine ⟨(S.preserves g).measurable,?_⟩
  change (r.map Prod.fst).map (S.act g) = r.map Prod.fst
  rw [Measure.map_map (S.preserves g).measurable measurable_fst]
  have hx := congrArg (fun m : Measure (X × X) ↦ m.map Prod.fst) hpres.map_eq
  rw [Measure.map_map measurable_fst hpres.measurable] at hx
  exact hx

theorem diagonal_bound (he : S.IsErgodic) (hq : IsJoining S S q)
    {A : Set X} (hA : MeasurableSet A) :
    q.real (diagonal X) * S.measure.real A ≤ q.real (A ×ˢ A) := by
  have : IsProbabilityMeasure q := hq.probability
  have hd := congrArg (fun m : Measure X ↦ m A) (diagonal_marginal he hq)
  rw [Measure.fst_apply hA,Measure.restrict_apply (measurable_fst hA),
    Measure.smul_apply,smul_eq_mul] at hd
  rw [Measure.real,Measure.real,← ENNReal.toReal_mul,← hd]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro ⟨x,y⟩ ⟨hx,hxy⟩
  change x = y at hxy
  subst y
  exact ⟨hx,hx⟩

end LightMixing.Components
end
end

/-! ## LightMixing.ExamplesComponentsLimit -/

/-! # A diagonal limit on almost every ergodic component -/

section
noncomputable section

namespace LightMixing.Components

open Mixing Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped Topology ENNReal ProbabilityTheory

variable {G X I Y : Type*} [CommGroup G] [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {S : Mixing.System G X} {q : Measure (X × X)} {p : Ultrafilter G}

def agrees (P : X → I) : Set (X × X) := {z | P z.1 = P z.2}

theorem coincidence_limit (hq : S.LimitCoupling p q)
    {P : X → I} (hP : Measurable P) :
    Tendsto (fun g ↦ S.measure.real (sameCell S P g)) (p : Filter G)
      (𝓝 (q.real (agrees P))) := by
  classical
  have : IsProbabilityMeasure q := hq.joining.probability
  let C (i : I) := P ⁻¹' {i}
  have hC (i : I) : MeasurableSet (C i) := hP (measurableSet_singleton _)
  have he (g : G) : S.measure.real (sameCell S P g) =
      ∑ i, S.measure.real (C i ∩ S.act g ⁻¹' C i) := by
    rw [show sameCell S P g = ⋃ i, C i ∩ S.act g ⁻¹' C i by
      ext x; simp [sameCell,C,eq_comm]]
    apply measureReal_iUnion_fintype _ (fun i ↦ (hC i).inter ((S.preserves g).measurable (hC i)))
    intro i j hij
    apply Set.disjoint_left.mpr
    exact fun x hi hj ↦ hij ((show P x = i from hi.1).symm.trans hj.1)
  have he' : q.real (agrees P) = ∑ i, q.real (C i ×ˢ C i) := by
    rw [show agrees P = ⋃ i, C i ×ˢ C i by ext z; simp [agrees,C,eq_comm]]
    apply measureReal_iUnion_fintype _ (fun i ↦ (hC i).prod (hC i))
    intro i j hij
    apply Set.disjoint_left.mpr
    exact fun z hi hj ↦ hij ((show P z.1 = i from hi.1).symm.trans hj.1)
  simp only [he,he']
  exact tendsto_finsetSum _ (fun i _ ↦ hq.real_limit (hC i) (hC i))

def prefixCode (f : X → ℕ → Bool) (n : ℕ) (x : X) (i : Fin n) : Bool := f x i

theorem prefix_measurable {f : X → ℕ → Bool} (hf : Measurable f) (n : ℕ) :
    Measurable (prefixCode f n) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp hf

omit [MeasurableSpace X] in
theorem prefix_anti (f : X → ℕ → Bool) :
    Antitone (fun n ↦ agrees (prefixCode f n)) := by
  intro n m hnm z hz
  exact funext fun i ↦ congrFun (show prefixCode f m z.1 = prefixCode f m z.2 from hz)
    ⟨i.val,lt_of_lt_of_le i.isLt hnm⟩

omit [MeasurableSpace X] in
theorem prefix_diagonal {f : X → ℕ → Bool} (hi : Function.Injective f) :
    (⋂ n, agrees (prefixCode f n)) = diagonal X := by
  ext z
  rw [mem_iInter]
  constructor
  · intro h
    apply hi
    exact funext fun i ↦ congrFun
      (show prefixCode f (i+1) z.1 = prefixCode f (i+1) z.2 from h (i+1)) ⟨i,by omega⟩
  · intro h n
    exact congrArg (prefixCode f n) (show z.1 = z.2 from h)

theorem diagonal_mass (hq : S.LimitCoupling p q)
    {f : X → ℕ → Bool} (hf : Measurable f) (hi : Function.Injective f)
    {b : ℝ} (hb : ∀ n, ∀ᶠ g in (p : Filter G), b ≤
      S.measure.real (sameCell S (prefixCode f n) g)) :
    b ≤ q.real (diagonal X) := by
  have : IsProbabilityMeasure q := hq.joining.probability
  have he (n : ℕ) : MeasurableSet (agrees (prefixCode f n)) :=
    measurableSet_eq_fun ((prefix_measurable hf n).comp measurable_fst)
      ((prefix_measurable hf n).comp measurable_snd)
  have ht := tendsto_measure_iInter_atTop (μ := q) (fun n ↦ (he n).nullMeasurableSet)
    (prefix_anti f) ⟨0,measure_ne_top _ _⟩
  rw [prefix_diagonal hi] at ht
  apply ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top q _)).comp ht)
  exact Eventually.of_forall fun n ↦ ge_of_tendsto
    (coincidence_limit hq (prefix_measurable hf n)) (hb n)

variable [StandardBorelSpace X] [Countable G]

theorem component_partial {f : X → ℕ → Bool} (hf : Measurable f) (hi : Function.Injective f)
    (he : S.IsErgodic) {g : ℕ → G} (hg : Tendsto g atTop cofinite)
    {b : ℝ} (hb : 0 ≤ b)
    (hret : ∀ n N : ℕ, ∃ j ≥ N, b < S.measure.real (sameCell S (prefixCode f n) (g j))) :
    PartialRigiditySequence S b := by
  choose j hj hreturn using fun n ↦ hret n n
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let r := u.map (g ∘ j)
  have hr : r ∈ freeUltrafilters G := (Filter.map_mono hu).trans (hg.comp hjt)
  obtain ⟨q,hq⟩ := S.exists_limitCoupling r
  have hm : b ≤ q.real (diagonal X) := by
    apply diagonal_mass hq hf hi
    intro n
    change ∀ᶠ k in (u : Filter ℕ), b ≤
      S.measure.real (sameCell S (prefixCode f n) (g (j k)))
    filter_upwards [(eventually_ge_atTop n).filter_mono hu] with k hk
    refine (hreturn k).le.trans (measureReal_mono ?_)
    intro x hx
    exact prefix_anti f hk (show (x,S.act (g (j k)) x) ∈ agrees (prefixCode f k) from hx)
  apply partialRigiditySequence_of_ultrafilter hr hb
  intro A hA
  exact ⟨_,hq.real_limit hA hA,
    (mul_le_mul_of_nonneg_right hm measureReal_nonneg).trans (diagonal_bound he hq.joining hA)⟩

variable [Nonempty X] {R : Mixing.System G Y} (F : FactorMap S R)

/-- Lemma 5.7. For an invariant factor, almost every ergodic conditional law
inherits partial rigidity. The subsequence may depend on the component.
The conclusion applies to any ergodic decomposition by taking its label map. -/
theorem lemma5_7 (hfix : ∀ g, R.act g = id)
    {a : ℝ} (ha : 0 < a) (h : PartialRigiditySequence S a) :
    ∀ᵐ y ∂R.measure, ∃ hInv : ∀ g, MeasurePreserving (S.act g)
      (F.conditionalKernel y) (F.conditionalKernel y),
      (S.withInvariantMeasure (F.conditionalKernel y) hInv).IsErgodic →
        PartialRigiditySequence (S.withInvariantMeasure (F.conditionalKernel y) hInv) (a/4) := by
  obtain ⟨g,hg,hr⟩ := h
  obtain ⟨f,hf,hi⟩ := measurable_injection_nat_bool_of_countablySeparated X
  have hInv : ∀ᵐ y ∂R.measure, ∀ u, MeasurePreserving (S.act u)
      (F.conditionalKernel y) (F.conditionalKernel y) := by
    refine ae_all_iff.mpr fun u ↦ ?_
    filter_upwards [F.ae_conditionalKernel_equivariant u] with y hy
    exact ⟨(S.preserves u).measurable,by simpa only [hfix,id_eq] using hy⟩
  have hr' (n : ℕ) := component_returns F ha (show Returns S g a from hr) (prefix_measurable hf n)
  filter_upwards [hInv,ae_all_iff.mpr hr'] with y hy hy'
  exact ⟨hy,fun he ↦ component_partial hf hi he hg (by positivity) hy'⟩

end LightMixing.Components
end
end

/-! ## LightMixing.ExamplesFlowDomination -/

/-! # The diagonal domination in the flow disjointness criterion -/

section
noncomputable section

namespace LightMixing.Flow

open Mixing MeasureTheory Filter Set MeasurableSpace LightMixing.Components
open scoped Topology ENNReal

variable {G X W : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace W]
    {S : Mixing.System G W} {T : Mixing.System G X}
    {p : Ultrafilter G} {q : Measure (W × W)} {a : ℝ}

theorem partial_inverse (hr : T.IsPartiallyRigidAlong p a) :
    T.IsPartiallyRigidAlong (inverseUltrafilter p) a := by
  intro A hA
  rw [← T.setIntegral_eventLimit _ hA hA,← T.setIntegral_eventLimit_flip p hA hA,
    T.setIntegral_eventLimit p hA hA]
  exact hr A hA

theorem rectangle_domination (F : FactorMap S T) (hq : S.LimitCoupling p q)
    (hr : T.IsPartiallyRigidAlong p a)
    {A : Set X} (hA : MeasurableSet A)
    {B : Set W} (hB : MeasurableSet B) (hsub : B ⊆ F.toFun ⁻¹' A) :
    a * S.measure.real B ≤ q.real ((F.toFun ⁻¹' A) ×ˢ B) := by
  rw [hq.real_rect (F.preserves.measurable hA) hB,
    S.setIntegral_eventLimit_flip p (F.preserves.measurable hA) hB, mul_comm,
    ← smul_eq_mul, ← setIntegral_const]
  apply integral_mono_ae (integrable_const _)
    (S.integrable_eventLimit _ _).integrableOn
  apply (ae_restrict_iff' hB).mpr
  have hb := T.ae_event_dominated_of_partialRigidity _ _ (partial_inverse hr) hA
  filter_upwards [F.eventLimit_comp (inverseUltrafilter p) hA,
    F.preserves.quasiMeasurePreserving.ae hb] with x hx hx'
  intro hxb
  rw [hx]
  rw [indicator_of_mem (show F.toFun x ∈ A from hsub hxb)] at hx'
  exact hx'

theorem finite_domination (F : FactorMap S T) (hq : S.LimitCoupling p q)
    (hr : T.IsPartiallyRigidAlong p a)
    {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {P : X → I} (hP : Measurable P) {B : Set W} (hB : MeasurableSet B) :
    a * S.measure.real B ≤ q.real (agrees (P ∘ F.toFun) ∩ Prod.snd ⁻¹' B) := by
  have : IsProbabilityMeasure q := hq.joining.probability
  let A (i : I) := P ⁻¹' {i}
  let C (i : I) := B ∩ (F.toFun ⁻¹' A i)
  let D (i : I) := (F.toFun ⁻¹' A i) ×ˢ C i
  have hA (i : I) : MeasurableSet (A i) := hP (measurableSet_singleton i)
  have hC (i : I) : MeasurableSet (C i) := hB.inter (F.preserves.measurable (hA i))
  have hD (i : I) : MeasurableSet (D i) := (F.preserves.measurable (hA i)).prod (hC i)
  have hd (i j : I) (hij : i ≠ j) : _root_.Disjoint (C i) (C j) :=
    Set.disjoint_left.mpr fun x hi hj ↦
      hij ((show P (F.toFun x) = i from hi.2).symm.trans hj.2)
  have hd' (i j : I) (hij : i ≠ j) : _root_.Disjoint (D i) (D j) :=
    Set.disjoint_left.mpr fun _ hi hj ↦ Set.disjoint_left.mp (hd i j hij) hi.2 hj.2
  have he : S.measure.real B = ∑ i, S.measure.real (C i) := by
    rw [← measureReal_iUnion_fintype (fun i j h ↦ hd i j h) hC,
      show (⋃ i, C i) = B by ext; simp [C,A]]
  have hsub : (⋃ i, D i) ⊆ agrees (P ∘ F.toFun) ∩ Prod.snd ⁻¹' B := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact ⟨(show P (F.toFun z.1) = i from hi.1).trans
      (show P (F.toFun z.2) = i from hi.2.2).symm,hi.2.1⟩
  have he' := measureReal_mono (μ := q) hsub
  rw [measureReal_iUnion_fintype (fun i j h ↦ hd' i j h) hD] at he'
  rw [he,Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ ↦ rectangle_domination F hq hr (hA i)
    (hC i) inter_subset_right).trans he'

/-- Inequality (diagonal) integrated over an arbitrary future event. -/
theorem diagonal_domination [CountablySeparated X]
    (F : FactorMap S T) (hq : S.LimitCoupling p q) (hr : T.IsPartiallyRigidAlong p a)
    {B : Set W} (hB : MeasurableSet B) :
    a * S.measure.real B ≤ q.real (agrees F.toFun ∩ Prod.snd ⁻¹' B) := by
  have : IsProbabilityMeasure q := hq.joining.probability
  obtain ⟨f,hf,hi⟩ := measurable_injection_nat_bool_of_countablySeparated X
  let D (n : ℕ) := agrees (prefixCode f n ∘ F.toFun) ∩ Prod.snd ⁻¹' B
  have hm (n : ℕ) : MeasurableSet (D n) :=
    (measurableSet_eq_fun (((prefix_measurable hf n).comp F.preserves.measurable).comp measurable_fst)
      (((prefix_measurable hf n).comp F.preserves.measurable).comp measurable_snd)).inter
        (measurable_snd hB)
  have hd : Antitone D := by
    intro i j hij z hz
    exact ⟨prefix_anti (f ∘ F.toFun) hij hz.1,hz.2⟩
  have he : (⋂ n, D n) = agrees F.toFun ∩ Prod.snd ⁻¹' B := by
    ext z
    have hx : (∀ n, prefixCode f n (F.toFun z.1) = prefixCode f n (F.toFun z.2)) ↔
        F.toFun z.1 = F.toFun z.2 := by
      change (∀ n, (F.toFun z.1,F.toFun z.2) ∈ agrees (prefixCode f n)) ↔ _
      rw [← mem_iInter,prefix_diagonal hi]
      rfl
    simp only [D,mem_iInter,mem_inter_iff,agrees,mem_ofPred_eq,Function.comp_apply,
      forall_and,forall_const,hx]
  have ht := tendsto_measure_iInter_atTop (μ := q) (fun n ↦ (hm n).nullMeasurableSet)
    hd ⟨0,measure_ne_top _ _⟩
  rw [he] at ht
  exact ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top q _)).comp ht)
    (Eventually.of_forall fun n ↦ finite_domination F hq hr (prefix_measurable hf n) hB)

/-- Domination of the law obtained by replacing the future X value by
the current one, even on events involving all the other coordinates. -/
theorem mixed_law_domination [CountablySeparated X]
    (F : FactorMap S T) (hq : S.LimitCoupling p q) (hr : T.IsPartiallyRigidAlong p a)
    (M : W × W → W) (hm : Measurable M)
    (he : ∀ z : W × W, F.toFun z.1 = F.toFun z.2 → M z = z.2)
    (B : Set W) (hB : MeasurableSet B) :
    a * S.measure.real B ≤ (q.map M).real B := by
  have : IsProbabilityMeasure q := hq.joining.probability
  have hmap : (q.map M).real B = q.real (M ⁻¹' B) := by
    simp only [Measure.real,Measure.map_apply hm hB]
  rw [hmap]
  refine (diagonal_domination F hq hr hB).trans (measureReal_mono ?_)
  intro z hz
  rw [mem_preimage,he z hz.1]
  exact hz.2

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowLift -/

/-! # The law of a present point and a future factor value -/

section
noncomputable section

namespace LightMixing.Flow

open Mixing MeasureTheory ProbabilityTheory Set Filter LightMixing.Coupling
open scoped ENNReal Topology ProbabilityTheory

variable {G W V : Type*} [CommGroup G] [MeasurableSpace W] [MeasurableSpace V]
    [StandardBorelSpace W] [Nonempty W]
    {S : Mixing.System G W} {T : Mixing.System G V} {p : Ultrafilter G}
    {q : Measure (W × W)}

theorem conditional_weight (F : FactorMap S T) {A : Set W} (hA : MeasurableSet A) :
    T.measure.withDensity (fun v ↦ F.conditionalKernel v A) =
      (S.measure.restrict A).map F.toFun := by
  ext B hB
  rw [withDensity_apply _ hB, ← Measure.compProd_apply_prod hB hA,
    F.compProd_conditionalKernel,coordinateGraph,
    Measure.map_apply (show Measurable (fun x ↦ (F.toFun x,x)) from
      F.preserves.measurable.prodMk measurable_id) (hB.prod hA),
    Measure.map_apply F.preserves.measurable hB,
    Measure.restrict_apply (F.preserves.measurable hB)]
  rfl

theorem restriction_formula (F : FactorMap S T) (hq : S.LimitCoupling p q)
    {A : Set W} (hA : MeasurableSet A) :
    (q.restrict (Prod.fst ⁻¹' A)).map (Prod.map F.toFun F.toFun) =
      (q.map (Prod.map F.toFun F.toFun)).withDensity
        (fun z ↦ F.conditionalKernel z.1 A) := by
  obtain ⟨u,hu,he,he'⟩ := hq.project_restriction F hA
  have hw : u =ᵐ[T.measure] fun v ↦ F.conditionalKernel v A :=
    (withDensity_eq_iff_of_sigmaFinite hu.aemeasurable
      (F.conditionalKernel.measurable_coe hA).aemeasurable).mp
      (he.trans (conditional_weight F hA).symm)
  rw [he']
  exact withDensity_congr_ae ((hq.factor F).joining.fst.quasiMeasurePreserving.ae_eq_comp hw)

/-- The future factor and present full point can be sampled by drawing
the pair of factor values first, then sampling the present point from its
original conditional law. -/
theorem mixed_factor_law (F : FactorMap S T) (hq : S.LimitCoupling p q) :
    q.map (Prod.map (id : W → W) F.toFun) =
      ((q.map (Prod.map F.toFun F.toFun)) ⊗ₘ
        F.conditionalKernel.comap Prod.fst measurable_fst).map
        (fun z : (V × V) × W ↦ (z.2,z.1.2)) := by
  have := hq.joining.probability
  have hf := F.preserves.measurable
  have m : Measurable (fun z : (V × V) × W ↦ (z.2,z.1.2)) := by fun_prop
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply (measurable_id.prodMap hf) (hA.prod hB),
    Measure.map_apply m (hA.prod hB)]
  have hpre : (fun z : (V × V) × W ↦ (z.2,z.1.2)) ⁻¹' (A ×ˢ B) =
      ((Prod.snd : V × V → V) ⁻¹' B) ×ˢ A := Set.ext fun _ ↦ and_comm
  rw [hpre, Measure.compProd_apply_prod (measurable_snd hB) hA]
  have ht := congrArg (fun μ : Measure (V × V) ↦ μ (Prod.snd ⁻¹' B))
    (restriction_formula F hq hA)
  rw [Measure.map_apply (hf.prodMap hf) (measurable_snd hB),
    Measure.restrict_apply ((hf.prodMap hf) (measurable_snd hB)),
    inter_comm, withDensity_apply _ (measurable_snd hB)] at ht
  exact ht

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowProduct -/

/-! # Couplings of independent factors on all measurable events -/

section
noncomputable section

namespace LightMixing.Flow

open Mixing MeasureTheory Set Filter LightMixing.Coupling
open scoped ENNReal Topology

variable {G E X Y Z : Type*} [CommGroup G] [MeasurableSpace E] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]

theorem ext_four {q r : Measure ((E × X) × Y × Z)}
    [IsFiniteMeasure q] [IsFiniteMeasure r]
    (he : ∀ A B C D, MeasurableSet A → MeasurableSet B → MeasurableSet C → MeasurableSet D →
      q ((A ×ˢ B) ×ˢ (C ×ˢ D)) = r ((A ×ˢ B) ×ˢ (C ×ˢ D))) :
    q = r := by
  have h (U : Set (E × X)) (hU : MeasurableSet U) (C : Set Y) (D : Set Z)
      (hC : MeasurableSet C) (hD : MeasurableSet D) :
      q (U ×ˢ (C ×ˢ D)) = r (U ×ˢ (C ×ˢ D)) := by
    have hc : column q (C ×ˢ D) = column r (C ×ˢ D) := by
      have : IsFiniteMeasure (column q (C ×ˢ D)) := by unfold column; infer_instance
      apply Measure.ext_prod
      intro A B hA hB
      rw [column_apply _ (hA.prod hB),column_apply _ (hA.prod hB)]
      exact he A B C D hA hB hC hD
    rw [← column_apply q hU,← column_apply r hU,hc]
  apply Measure.ext_prod
  intro U V hU hV
  have hc : ((q.restrict (Prod.fst ⁻¹' U)).snd) =
      ((r.restrict (Prod.fst ⁻¹' U)).snd) := by
    apply Measure.ext_prod
    intro C D hC hD
    rw [Measure.snd_apply (hC.prod hD),Measure.snd_apply (hC.prod hD),
      Measure.restrict_apply (measurable_snd (hC.prod hD)),
      Measure.restrict_apply (measurable_snd (hC.prod hD)),inter_comm]
    exact h U hU C D hC hD
  have hx := congrArg (fun m : Measure (Y × Z) ↦ m V) hc
  rw [Measure.snd_apply hV,Measure.snd_apply hV,
    Measure.restrict_apply (measurable_snd hV),
    Measure.restrict_apply (measurable_snd hV),inter_comm] at hx
  exact hx

def regroup (u : (Y × Y) × Z × Z) : (Y × Z) × Y × Z :=
  ((u.1.1,u.2.1), (u.1.2,u.2.2))

theorem regroup_measurable :
    Measurable (regroup : (Y × Y) × Z × Z → (Y × Z) × Y × Z) := by
  unfold regroup
  fun_prop

theorem product_law {R : Mixing.System G Y} {T : Mixing.System G Z}
    {q : Measure ((Y × Z) × Y × Z)} {p : Ultrafilter G}
    {r : Measure (Y × Y)} {s : Measure (Z × Z)}
    (hq : (product_isJoining R T).system.LimitCoupling p q)
    (hr : R.LimitCoupling p r) (hs : T.LimitCoupling p s) :
    q = (r.prod s).map regroup := by
  have := hq.joining.probability
  have := hr.joining.probability
  have := hs.joining.probability
  apply ext_four
  intro A B C D hA hB hC hD
  rw [product_coefficient hq hr hs hA hB hC hD,Measure.map_apply regroup_measurable
    ((hA.prod hB).prod (hC.prod hD)),← Measure.prod_prod]
  congr 1
  ext z
  exact and_and_and_comm

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowVariation -/

/-! # Total-variation contraction under the fixed kernel and projection -/

section
noncomputable section

namespace LightMixing.Flow

open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]


/-- Uniform continuity on bounded measurable real tests. -/
def VerticalContinuous (s : Measure (Z × Z)) (F : ℕ → Z ≃ᵐ Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ H : Z × Z → ℝ, Measurable H → (∀ z, |H z| ≤ 1) →
    |(∫ z, H (z.1,F i z.2) ∂s) - ∫ z, H z ∂s| ≤ ε

def paste (w : ((Y × Z) × (Y × Z)) × ((X × Y) × Z)) : ((X × Y) × Z) := ((w.2.1.1,w.1.2.1),w.1.2.2)

theorem paste_measurable : Measurable (paste : ((Y × Z) × (Y × Z)) × ((X × Y) × Z) → ((X × Y) × Z)) := by
  unfold paste
  fun_prop

variable (K : ProbabilityTheory.Kernel (Y × Z) ((X × Y) × Z)) [IsMarkovKernel K]
    (r : Measure (Y × Y)) (s : Measure (Z × Z))

def lifted : Measure ((X × Y) × Z) :=
  (((r.prod s).map regroup) ⊗ₘ K.comap Prod.fst measurable_fst).map paste

def evalEvent (A : Set ((X × Y) × Z)) (u : (Y × Z) × (Y × Z)) : ℝ≥0∞ :=
  K u.1 (Prod.mk u ⁻¹' paste ⁻¹' A)

theorem evalEvent_measurable {A : Set ((X × Y) × Z)} (hA : MeasurableSet A) :
    Measurable (evalEvent K A) :=
  Kernel.measurable_kernel_prodMk_left (κ := K.comap Prod.fst measurable_fst)
    (paste_measurable hA)

def evalTest (A : Set ((X × Y) × Z)) (z : Z × Z) : ℝ≥0∞ :=
  ∫⁻ y, evalEvent K A (regroup (y,z)) ∂r

variable [IsProbabilityMeasure r] [IsProbabilityMeasure s]

theorem evalTest_measurable {A : Set ((X × Y) × Z)} (hA : MeasurableSet A) :
    Measurable (evalTest K r A) := by
  apply Measurable.lintegral_prod_left
  exact (evalEvent_measurable K hA).comp regroup_measurable

theorem evalTest_le (A : Set ((X × Y) × Z)) (z : Z × Z) : evalTest K r A z ≤ 1 := by
  calc
    _ ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂r := lintegral_mono (fun _ ↦ prob_le_one)
    _ = 1 := by simp

theorem evalTest_integral {A : Set ((X × Y) × Z)} (hA : MeasurableSet A) :
    (lifted K r s).real A = ∫ z, (evalTest K r A z).toReal ∂s := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (evalTest_measurable K r hA).ennreal_toReal.aestronglyMeasurable]
  have ht (z : Z × Z) : evalTest K r A z ≠ ∞ :=
    (lt_of_le_of_lt (evalTest_le K r A z) ENNReal.one_lt_top).ne
  simp only [ENNReal.ofReal_toReal (ht _)]
  rw [Measure.real,lifted,Measure.map_apply paste_measurable hA,
    Measure.compProd_apply (paste_measurable hA)]
  change (∫⁻ u, evalEvent K A u ∂(r.prod s).map regroup).toReal = _
  rw [lintegral_map (evalEvent_measurable K hA) regroup_measurable]
  exact congrArg ENNReal.toReal (lintegral_prod_symm (μ := r) (ν := s) _
    ((evalEvent_measurable K hA).comp regroup_measurable).aemeasurable)

theorem variation_lifted (F : ℕ → Z ≃ᵐ Z) (h : VerticalContinuous s F) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ A : Set ((X × Y) × Z), MeasurableSet A →
      |((lifted K r s).map (Prod.map id (F i))).real A - (lifted K r s).real A| ≤ ε := by
  intro ε hε
  filter_upwards [h ε hε] with i hi
  intro A hA
  have hm : Measurable (Prod.map (id : X × Y → X × Y) (F i)) :=
    measurable_id.prodMap (F i).measurable
  have hmap : ((lifted K r s).map (Prod.map id (F i))).real A =
      (lifted K r s).real (Prod.map id (F i) ⁻¹' A) := by
    simp only [Measure.real,Measure.map_apply hm hA]
  rw [hmap,evalTest_integral K r s (hm hA),evalTest_integral K r s hA]
  apply hi (fun z ↦ (evalTest K r A z).toReal) (evalTest_measurable K r hA).ennreal_toReal
  intro z
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (evalTest_le K r A z)).trans_eq ENNReal.toReal_one

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowCriterion -/

/-! # The ergodic case of Proposition 5.8 -/

section
noncomputable section

namespace LightMixing.Flow

open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G X Y Z : Type*} [CommGroup G]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]


def chooseMixed (w : ((X × Y) × Z) × ((X × Y) × Z)) : ((X × Y) × Z) := ((w.1.1.1,w.2.1.2),w.2.2)

theorem chooseMixed_measurable : Measurable (chooseMixed : ((X × Y) × Z) × ((X × Y) × Z) → ((X × Y) × Z)) := by
  unfold chooseMixed
  fun_prop

variable [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    {S : Mixing.System G ((X × Y) × Z)} {U : Mixing.System G X}
    {R : Mixing.System G Y} {T : Mixing.System G Z} {p : Ultrafilter G}

theorem mixed_law_lifted
    (H : FactorMap S (product_isJoining R T).system)
    (hH : H.toFun = Prod.map Prod.snd id)
    {q : Measure (((X × Y) × Z) × ((X × Y) × Z))} {r : Measure (Y × Y)} {s : Measure (Z × Z)}
    (hq : S.LimitCoupling p q) (hr : R.LimitCoupling p r) (hs : T.LimitCoupling p s) :
    q.map chooseMixed = lifted H.conditionalKernel r s := by
  have h := mixed_factor_law H hq
  rw [product_law (hq.factor H) hr hs] at h
  let M : ((X × Y) × Z) × (Y × Z) → ((X × Y) × Z) := fun z ↦ ((z.1.1.1,z.2.1),z.2.2)
  have hm : Measurable M := by unfold M; fun_prop
  have ht := congrArg (fun μ : Measure (((X × Y) × Z) × Y × Z) ↦ μ.map M) h
  rw [Measure.map_map hm (measurable_id.prodMap H.preserves.measurable),
    Measure.map_map hm (by fun_prop),hH] at ht
  exact ht

/-- For an ergodic joining with a partially rigid X factor and independent
Y and Z factors, the total variation condition implies independence of
the whole XY factor from Z. -/
theorem criterion_ergodic
    {ξ : Measure (X × Y)} {μ : Measure ((X × Y) × Z)}
    (hXY : IsJoining U R ξ) (h : IsJoining hXY.system T μ) (he : h.system.IsErgodic)
    (hyz : μ.map (Prod.map Prod.snd id) = R.measure.prod T.measure)
    {a : ℝ} (ha : 0 < a) (hp : U.IsPartiallyRigidAlong p a)
    (F : ℕ → Z ≃ᵐ Z) (hcomm : ∀ i g, F i ∘ T.act g = T.act g ∘ F i)
    (herg : ∀ i j, i ≠ j → Ergodic ((F i).symm ∘ F j) T.measure)
    (hTV : ∀ s, T.LimitCoupling p s → VerticalContinuous s F) :
    μ = ξ.prod T.measure := by
  let A := hXY.fstFactor.comp h.fstFactor
  let H : FactorMap h.system (product_isJoining R T).system :=
    ⟨Prod.map Prod.snd id, ⟨measurable_snd.prodMap measurable_id, hyz⟩, fun _ ↦ rfl⟩
  obtain ⟨q,hq⟩ := h.system.exists_limitCoupling p
  obtain ⟨r,hr⟩ := R.exists_limitCoupling p
  obtain ⟨s,hs⟩ := T.exists_limitCoupling p
  have := hq.joining.probability
  have := hr.joining.probability
  have := hs.joining.probability
  let γ := q.map chooseMixed
  have : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff chooseMixed_measurable.aemeasurable).mpr inferInstance
  have hdom := mixed_law_domination A hq hp chooseMixed chooseMixed_measurable
    (fun z hz ↦ Prod.ext (Prod.ext hz rfl) rfl)
  have hf : h.system.measure.fst = ξ := h.fst.map_eq
  have hsnd : h.system.measure.snd = T.measure := h.snd.map_eq
  change h.system.measure = _
  refine Eq.trans (b := h.system.measure.fst.prod h.system.measure.snd) ?_
    (congrArg₂ Measure.prod hf hsnd)
  apply independence_of_vertical_continuity h.system he F _ _ γ ha hdom
  · unfold γ
    rw [mixed_law_lifted H rfl hq hr hs]
    exact variation_lifted _ _ _ F (hTV s hs)
  · intro i g
    funext z
    exact Prod.ext rfl (congrFun (hcomm i g) z.2)
  · rwa [hsnd]

/-- Disjointness of Y and Z supplies the required product marginal. -/
theorem criterion_of_disjoint
    {ξ : Measure (X × Y)} {μ : Measure ((X × Y) × Z)}
    (hXY : IsJoining U R ξ) (h : IsJoining hXY.system T μ) (he : h.system.IsErgodic)
    (hyz : Mixing.Disjoint R T)
    {a : ℝ} (ha : 0 < a) (hseq : PartialRigiditySequence U a)
    (F : ℕ → Z ≃ᵐ Z) (hcomm : ∀ i g, F i ∘ T.act g = T.act g ∘ F i)
    (herg : ∀ i j, i ≠ j → Ergodic ((F i).symm ∘ F j) T.measure)
    (P : Set (Ultrafilter G))
    (hcover : ∀ p ∈ freeUltrafilters G, p ∈ P ∨ inverseUltrafilter p ∈ P)
    (hTV : ∀ p ∈ P, ∀ s, T.LimitCoupling p s → VerticalContinuous s F) :
    μ = ξ.prod T.measure := by
  let I : FactorMap T T := ⟨id,MeasurePreserving.id _,fun _ ↦ rfl⟩
  have hprod := hyz _ (h.map hXY.sndFactor I)
  obtain ⟨p,hfree,hp⟩ := partialRigidityUltrafilter_of_sequence _ hseq
  rcases hcover p hfree with h'|h'
  · exact criterion_ergodic hXY h he hprod ha hp F hcomm herg (hTV _ h')
  · exact criterion_ergodic hXY h he hprod ha (partial_inverse hp) F hcomm herg (hTV _ h')

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowNames -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G W X ι : Type*} [CommGroup G] [MeasurableSpace W] [MeasurableSpace X]
    [Countable ι] {S : Mixing.System G W} {T : Mixing.System G X}
    {p : Ultrafilter G} {q : Measure (W × W)}

/-- Every invariant binary test has the same value in the two coordinates
of any limiting graph law. -/
theorem fixed_test (hq : S.LimitCoupling p q) (L : W → Bool)
    (hm : Measurable L) (hf : ∀ g, L ∘ S.act g = L) :
    ∀ᵐ z ∂q, L z.1 = L z.2 := by
  let A (b : Bool) := L ⁻¹' {b}
  have ha (b : Bool) : MeasurableSet (A b) := hm (measurableSet_singleton _)
  have hz (b : Bool) : q ((A b) ×ˢ (A b)ᶜ) = 0 := by
    refine tendsto_nhds_unique (hq.limit _ _ (ha b) (ha b).compl)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun g ↦ ?_))
    have h : S.act g ⁻¹' A b = A b := by
      unfold A
      rw [← preimage_comp,hf]
    simp only [preimage_compl,h,inter_compl_self,measure_empty]
  filter_upwards [ae_all_iff.mpr fun b ↦ measure_eq_zero_iff_ae_notMem.mp (hz b)] with z h
  exact (Classical.byContradiction fun e ↦ h (L z.1) ⟨rfl,Ne.symm e⟩)

theorem fixed_names (hq : S.LimitCoupling p q) (L : W → ι → Bool)
    (hm : Measurable L) (hf : ∀ g, L ∘ S.act g = L) :
    ∀ᵐ z ∂q, L z.1 = L z.2 := by
  have h (i : ι) : ∀ᵐ z ∂q, L z.1 i = L z.2 i := by
    apply fixed_test hq (fun x ↦ L x i) ((measurable_pi_apply i).comp hm)
    intro g
    funext x
    exact congrFun (congrFun (hf g) x) i
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact funext hz

theorem tagged_sets (L : W → ι → Bool) (hl : Measurable L)
    (u : ℕ → W → W) (hu : ∀ i, Measurable (u i)) :
    ∃ D : ℕ → Set (W × W), (∀ i, MeasurableSet (D i)) ∧
      Pairwise (fun i j ↦ _root_.Disjoint (D i) (D j)) ∧
      ∀ i x y, (∀ j, L (u j x) = L (u j y)) →
        Function.Injective (fun j ↦ L (u j y)) → (x,u i y) ∈ D i := by
  let E (i : ℕ) := {z : W × W | L (u i z.1) = L z.2}
  have he (i) : MeasurableSet (E i) :=
    measurableSet_eq_fun (hl.comp ((hu i).comp measurable_fst)) (hl.comp measurable_snd)
  let D (i : ℕ) := E i ∩ ⋂ j, ⋂ (_ : j ≠ i), (E j)ᶜ
  refine ⟨D,fun i ↦ (he i).inter (MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ (he j).compl),?_,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact mem_iInter.mp (mem_iInter.mp hy.2 i) hij hx.1
  · intro i x y hx hy
    refine ⟨hx i,mem_iInter.mpr fun j ↦ mem_iInter.mpr fun h ↦ ?_⟩
    intro h'
    exact h (hy ((hx j).symm.trans h'))

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowIndependence -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G W Z X : Type*} [CommGroup G] [MeasurableSpace W] [MeasurableSpace Z]
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {S : Mixing.System G (W × Z)} {T : Mixing.System G X}
    {p : Ultrafilter G} {q : Measure ((W × Z) × (W × Z))}

private theorem no_disjoint_sequence {V : Type*} [MeasurableSpace V]
    (γ : Measure V) [IsProbabilityMeasure γ] (D : ℕ → Set V)
    (hm : ∀ i, MeasurableSet (D i))
    (hd : Pairwise fun i j ↦ _root_.Disjoint (D i) (D j))
    {b : ℝ} (hb : 0 < b) (h : ∀ᶠ i in atTop, b ≤ γ.real (D i)) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / b)
  let I := Finset.Ico N (N+k)
  have hsum : (∑ i ∈ I, γ.real (D i)) ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun _ _ _ _ e ↦ hd e) (fun i _ ↦ hm i)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hle : (∑ _i ∈ I, b) ≤ 1 :=
    (Finset.sum_le_sum fun i hi ↦ hN i (Finset.mem_Ico.mp hi).1).trans hsum
  have hcard : I.card = k := by simp [I]
  rw [Finset.sum_const,hcard,nsmul_eq_mul] at hle
  exact ((div_lt_iff₀ hb).mp hk).not_ge hle

/-- No ergodicity assumption on S is needed. Recording the original point
as a tag allows simultaneous testing of the invariant names of all translates.
This replaces disintegration over ergodic components. -/
theorem independence_of_tagged_continuity [Countable G]
    (A : FactorMap S T) (hq : S.LimitCoupling p q)
    {a : ℝ} (ha : 0 < a) (hr : T.IsPartiallyRigidAlong p a)
    (M : (W × Z) × (W × Z) → (W × Z)) (hm : Measurable M)
    (hM : ∀ z : (W × Z) × (W × Z), A.toFun z.1 = A.toFun z.2 → M z = z.2)
    (hprod : ∀ g, MeasurePreserving (S.act g) (S.measure.fst.prod S.measure.snd)
      (S.measure.fst.prod S.measure.snd))
    (F : ℕ → Z ≃ᵐ Z)
    (hcomm : ∀ i g, Prod.map (id : W → W) (F i) ∘ S.act g =
      S.act g ∘ Prod.map id (F i))
    (herg : ∀ i j, i ≠ j → Ergodic ((F i).symm ∘ F j) S.measure.snd)
    (htv : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ D, MeasurableSet D →
      |((q.map (fun z ↦ (z.1,M z))).map (Prod.map id (Prod.map id (F i)))).real D -
        (q.map (fun z ↦ (z.1,M z))).real D| ≤ ε) :
    S.measure = S.measure.fst.prod S.measure.snd := by
  by_contra hne
  have := hq.joining.probability
  let u (i : ℕ) := Prod.map (id : W → W) (F i)
  have hu (i : ℕ) : Measurable (u i) := measurable_id.prodMap (F i).measurable
  obtain ⟨E,c,L,he,hne',hc,hl,hfix,hi⟩ := distinct_names S hprod hne F hcomm herg
  have : Countable c := hc.to_subtype
  obtain ⟨D,hd,hdis,hgood⟩ := tagged_sets L hl u hu
  have hL (i : ℕ) : ∀ᵐ z ∂q, L (u i z.1) = L (u i z.2) := by
    apply fixed_names hq (L ∘ u i) (hl.comp (hu i))
    intro g
    change (L ∘ Prod.map id (F i)) ∘ S.act g = _
    rw [Function.comp_assoc,hcomm,← Function.comp_assoc,hfix]
  let m : (W × Z) × (W × Z) → (W × Z) × (W × Z) := fun z ↦ (z.1,M z)
  have htag : Measurable m := measurable_fst.prodMk hm
  let γ := q.map m
  have : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff htag.aemeasurable).mpr inferInstance
  let b := a * S.measure.real E
  have hb : 0 < b := mul_pos ha (ENNReal.toReal_pos hne' (measure_ne_top _ _))
  have hdom (i : ℕ) : b ≤ (γ.map (Prod.map id (u i))).real (D i) := by
    have hv : Measurable (Prod.map (id : W × Z → W × Z) (u i)) :=
      measurable_id.prodMap (hu i)
    rw [show γ = q.map m from rfl,Measure.real,Measure.map_apply hv (hd i),
      Measure.map_apply htag (hv (hd i))]
    apply (diagonal_domination A hq hr he).trans
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr hL,hq.joining.snd.quasiMeasurePreserving.ae hi] with z hz hzi
    intro h
    change (z.1,u i (M z)) ∈ D i
    rw [hM z h.1]
    exact hgood i z.1 z.2 hz (hzi h.2)
  apply no_disjoint_sequence γ D hd hdis (half_pos hb)
  filter_upwards [htv (b/2) (half_pos hb)] with i hi
  have h : (γ.map (Prod.map id (u i))).real (D i) - γ.real (D i) ≤ b/2 :=
    (abs_le.mp (hi _ (hd i))).2
  linarith [hdom i]

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowTag -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G X Y Z : Type*} [CommGroup G]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

local notation "W" => ((X × Y) × Z)
local notation "V" => ((W × Y) × Z)

def tagged (z : W × W) : W × W := (z.1,chooseMixed z)

theorem tagged_measurable : Measurable (tagged : W × W → W × W) :=
  measurable_fst.prodMk chooseMixed_measurable

def tag (z : W) : V := ((z,z.1.2),z.2)

def restore (z : V) : W × W := (z.1.1,((z.1.1.1.1,z.1.2),z.2))

theorem tag_measurable : Measurable (tag : W → V) := by unfold tag; fun_prop

theorem restore_measurable : Measurable (restore : V → W × W) := by unfold restore; fun_prop

variable [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    {S : Mixing.System G ((X × Y) × Z)} {R : Mixing.System G Y}
    {T : Mixing.System G Z} {p : Ultrafilter G}

/-- Keep the entire present point as a tag on the mixed output.
The same total-variation estimate still holds. -/
theorem variation_tagged
    (H : FactorMap S (product_isJoining R T).system)
    (hH : H.toFun = Prod.map Prod.snd id)
    {q : Measure (W × W)} {r : Measure (Y × Y)} {s : Measure (Z × Z)}
    (hq : S.LimitCoupling p q) (hr : R.LimitCoupling p r) (hs : T.LimitCoupling p s)
    (F : ℕ → Z ≃ᵐ Z) (h : VerticalContinuous s F) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ A : Set (W × W), MeasurableSet A →
      |((q.map tagged).map (Prod.map id (Prod.map id (F i)))).real A -
        (q.map tagged).real A| ≤ ε := by
  have := hr.joining.probability
  have := hs.joining.probability
  let K := H.conditionalKernel.map tag
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ tag_measurable
  have ht : q.map tagged = (lifted K r s).map restore := by
    have hl := mixed_factor_law H hq
    rw [product_law (hq.factor H) hr hs] at hl
    let M : W × (Y × Z) → W × W := fun z ↦ (z.1,((z.1.1.1,z.2.1),z.2.2))
    have hm : Measurable M := by unfold M; fun_prop
    have hm' := congrArg (fun μ : Measure (W × Y × Z) ↦ μ.map M) hl
    rw [Measure.map_map hm (measurable_id.prodMap H.preserves.measurable),
      Measure.map_map hm (by fun_prop),hH] at hm'
    unfold lifted K
    rw [Kernel.comap_map_comm _ measurable_fst tag_measurable,
      Measure.compProd_map tag_measurable,
      Measure.map_map paste_measurable (measurable_id.prodMap tag_measurable),
      Measure.map_map restore_measurable
        (paste_measurable.comp (measurable_id.prodMap tag_measurable))]
    exact hm'
  rw [ht]
  intro ε hε
  filter_upwards [variation_lifted K r s F h ε hε] with i hi
  intro A hA
  have ht' : Measurable (Prod.map (id : W → W)
      (Prod.map (id : X × Y → X × Y) (F i))) :=
    measurable_id.prodMap (measurable_id.prodMap (F i).measurable)
  have ht'' : Measurable (Prod.map (id : W × Y → W × Y) (F i)) :=
    measurable_id.prodMap (F i).measurable
  have hv := hi _ (restore_measurable hA)
  simp only [Measure.real,Measure.map_apply ht'' (restore_measurable hA)] at hv
  simp only [Measure.real,Measure.map_apply ht' hA,
    Measure.map_apply restore_measurable (ht' hA),Measure.map_apply restore_measurable hA]
  exact hv

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowDisjoint -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G X Y Z : Type*} [CommGroup G] [Countable G]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    {U : Mixing.System G X} {R : Mixing.System G Y} {T : Mixing.System G Z}
    {p : Ultrafilter G}

/-- A joining whose YZ marginal is a product is independent between
XY and Z if X is partially rigid at a limit satisfying the TV criterion.
The joining and both X and Y are allowed to be nonergodic. -/
theorem criterion
    {ξ : Measure (X × Y)} {μ : Measure ((X × Y) × Z)}
    (hXY : IsJoining U R ξ) (h : IsJoining hXY.system T μ)
    (hyz : μ.map (Prod.map Prod.snd id) = R.measure.prod T.measure)
    {a : ℝ} (ha : 0 < a) (hp : U.IsPartiallyRigidAlong p a)
    (F : ℕ → Z ≃ᵐ Z) (hcomm : ∀ i g, F i ∘ T.act g = T.act g ∘ F i)
    (herg : ∀ i j, i ≠ j → Ergodic ((F i).symm ∘ F j) T.measure)
    (hTV : ∀ s, T.LimitCoupling p s → VerticalContinuous s F) :
    μ = ξ.prod T.measure := by
  let A := hXY.fstFactor.comp h.fstFactor
  let H : FactorMap h.system (product_isJoining R T).system :=
    ⟨Prod.map Prod.snd id, ⟨measurable_snd.prodMap measurable_id,hyz⟩, fun _ ↦ rfl⟩
  obtain ⟨q,hq⟩ := h.system.exists_limitCoupling p
  obtain ⟨r,hr⟩ := R.exists_limitCoupling p
  obtain ⟨s,hs⟩ := T.exists_limitCoupling p
  have hf : h.system.measure.fst = ξ := h.fst.map_eq
  have hsnd : h.system.measure.snd = T.measure := h.snd.map_eq
  refine Eq.trans (b := h.system.measure.fst.prod h.system.measure.snd) ?_
    (congrArg₂ Measure.prod hf hsnd)
  change h.system.measure = _
  refine independence_of_tagged_continuity A hq ha hp chooseMixed chooseMixed_measurable
    (fun z hz ↦ Prod.ext (Prod.ext hz rfl) rfl) ?_ F ?_ ?_
    (variation_tagged H rfl hq hr hs F (hTV s hs))
  · intro g
    rw [hf,hsnd]
    exact (hXY.system.preserves g).prod (T.preserves g)
  · intro i g
    funext z
    exact Prod.ext rfl (congrFun (hcomm i g) z.2)
  · rwa [hsnd]

/-- General form of Proposition 5.8, with an arbitrary family of
limits meeting every free ultrafilter or its inverse. -/
theorem disjoint_of_vertical_continuity
    {ξ : Measure (X × Y)} (hXY : IsJoining U R ξ) (hyz : Mixing.Disjoint R T)
    {a : ℝ} (ha : 0 < a) (hseq : PartialRigiditySequence U a)
    (F : ℕ → Z ≃ᵐ Z) (hcomm : ∀ i g, F i ∘ T.act g = T.act g ∘ F i)
    (herg : ∀ i j, i ≠ j → Ergodic ((F i).symm ∘ F j) T.measure)
    (P : Set (Ultrafilter G))
    (hcover : ∀ p ∈ freeUltrafilters G, p ∈ P ∨ inverseUltrafilter p ∈ P)
    (hTV : ∀ p ∈ P, ∀ s, T.LimitCoupling p s → VerticalContinuous s F) :
    Mixing.Disjoint hXY.system T := by
  intro μ h
  let I : FactorMap T T := ⟨id,MeasurePreserving.id _,fun _ ↦ rfl⟩
  have hprod := hyz _ (h.map hXY.sndFactor I)
  obtain ⟨p,hfree,hp⟩ := partialRigidityUltrafilter_of_sequence _ hseq
  rcases hcover p hfree with h'|h'
  · exact criterion hXY h hprod ha hp F hcomm herg (hTV _ h')
  · exact criterion hXY h hprod ha (partial_inverse hp) F hcomm herg (hTV _ h')

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowSequence -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open MeasurableSpace

variable {G X : Type*} [CommGroup G] [m : MeasurableSpace X] [StandardBorelSpace X]

theorem countable_pi_generator (X : Type*) [m : MeasurableSpace X]
    [StandardBorelSpace X] :
    ∃ C : Set (Set X), C.Countable ∧ IsPiSystem C ∧ generateFrom C = m ∧
      IsCountablySpanning C ∧ ∀ A ∈ C, MeasurableSet A := by
  let f (e : Finset ℕ) := ⋂ n ∈ e, natGeneratingSequence X n
  have hm (A : Set X) (hA : A ∈ range f) : MeasurableSet A := by
    obtain ⟨e,rfl⟩ := hA
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_natGeneratingSequence n
  refine ⟨range f,countable_range _,?_,?_,?_,hm⟩
  · rintro _ ⟨e,rfl⟩ _ ⟨d,rfl⟩ _
    refine ⟨e ∪ d,?_⟩
    ext x
    simp [f,or_imp,forall_and]
  · apply le_antisymm (generateFrom_le hm)
    refine le_trans (generateFrom_natGeneratingSequence X).symm.le (generateFrom_mono ?_)
    rintro _ ⟨n,rfl⟩
    exact ⟨{n},by simp [f]⟩
  · exact ⟨fun _ ↦ univ,fun _ ↦ ⟨∅,by simp [f]⟩,iUnion_const _⟩

/-- A limiting graph law along an ultrafilter refining a countably
generated filter is attained along an actual sequence, simultaneously
on all measurable rectangles. -/
theorem graph_limit_sequence (S : Mixing.System G X)
    {p : Ultrafilter G} {q : Measure (X × X)} (hq : S.LimitCoupling p q)
    (l : Filter G) [l.IsCountablyGenerated] (hl : (p : Filter G) ≤ l) :
    ∃ n : ℕ → G, Tendsto n atTop l ∧
      ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun k ↦ S.measure (A ∩ S.act (n k) ⁻¹' B)) atTop
        (𝓝 (q (A ×ˢ B))) := by
  have := hq.joining.probability
  obtain ⟨C,hc,hpi,hgen,hspan,hm⟩ := countable_pi_generator X
  have : Countable C := hc.to_subtype
  let r : C × C → G → ℝ≥0∞ := fun z g ↦ S.measure (z.1.1 ∩ S.act g ⁻¹' z.2.1)
  let d : C × C → ℝ≥0∞ := fun z ↦ q (z.1.1 ×ˢ z.2.1)
  let L := l ⊓ ⨅ z : C × C, comap (r z) (𝓝 (d z))
  have hpL : (p : Filter G) ≤ L := le_inf hl (le_iInf fun z ↦
    (hq.limit _ _ (hm _ z.1.2) (hm _ z.2.2)).le_comap)
  have : NeBot L := neBot_of_le hpL
  obtain ⟨n,hn⟩ := Filter.exists_seq_tendsto L
  refine ⟨n,hn.mono_right inf_le_left,?_⟩
  have ht (z : C × C) : Tendsto (r z ∘ n) atTop (𝓝 (d z)) :=
    tendsto_comap.comp (hn.mono_right (inf_le_right.trans (iInf_le _ z)))
  intro A B hA hB
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨s,hs⟩ := S.exists_limitCoupling (u.map n)
  have := hs.joining.probability
  have he : s = q := by
    refine ext_of_generate_finite _
      (generateFrom_eq_prod hgen hgen hspan hspan).symm (hpi.prod hpi) ?_
      (by rw [measure_univ,measure_univ])
    rintro _ ⟨D,hD,E,hE,rfl⟩
    have h' := hs.limit D E (hm D hD) (hm E hE)
    rw [Ultrafilter.coe_map,tendsto_map'_iff] at h'
    exact tendsto_nhds_unique h' ((ht (⟨D,hD⟩,⟨E,hE⟩)).mono_left hu)
  rw [← he]
  have h' := hs.limit A B hA hB
  rwa [Ultrafilter.coe_map,tendsto_map'_iff] at h'

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowProposition -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative

def positiveTimes : Filter (Multiplicative ℤ) := comap toAdd atTop

theorem time_dichotomy (p : Ultrafilter (Multiplicative ℤ))
    (hp : p ∈ freeUltrafilters (Multiplicative ℤ)) :
    (p : Filter (Multiplicative ℤ)) ≤ positiveTimes ∨
      (inverseUltrafilter p : Filter (Multiplicative ℤ)) ≤ positiveTimes := by
  have hfin (b : ℤ) : ∀ᶠ g in (p : Filter (Multiplicative ℤ)), g.toAdd ∉ Icc (-|b|) |b| := by
    refine Eventually.filter_mono hp ?_
    rw [eventually_cofinite]
    simpa only [not_not, Set.preimage,Set.mem_Icc] using (Set.finite_Icc (-|b|) |b|).preimage
      ((show Function.Injective (toAdd : Multiplicative ℤ → ℤ) from
        fun _ _ h ↦ congrArg ofAdd h).injOn)
  by_cases h : {g : Multiplicative ℤ | 0 ≤ g.toAdd} ∈ p
  · left
    apply Tendsto.le_comap
    rw [tendsto_atTop]
    intro b
    filter_upwards [hfin b,h] with g hg hpos
    change 0 ≤ g.toAdd at hpos
    by_contra! hn
    exact hg ⟨(neg_nonpos.mpr (abs_nonneg b)).trans hpos,
      hn.le.trans (le_abs_self b)⟩
  · right
    apply Tendsto.le_comap
    rw [inverseUltrafilter,Ultrafilter.coe_map,tendsto_map'_iff,tendsto_atTop]
    intro b
    have h' := Ultrafilter.compl_mem_iff_notMem.mpr h
    filter_upwards [hfin b,h'] with g hg hneg
    change ¬ 0 ≤ g.toAdd at hneg
    change b ≤ -g.toAdd
    by_contra! hn
    exact hg ⟨neg_le.mp (hn.le.trans (le_abs_self b)), (not_le.mp hneg).le.trans (abs_nonneg b)⟩

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def PositiveLimit (T : Mixing.System (Multiplicative ℤ) Z) (s : Measure (Z × Z)) : Prop :=
  ∃ n : ℕ → ℤ, Tendsto n atTop atTop ∧
    ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun k ↦ T.measure (A ∩ T.act (ofAdd (n k)) ⁻¹' B)) atTop
        (𝓝 (s (A ×ˢ B)))

def TVAtZero (s : Measure (Z × Z)) (F : ℝ → Z ≃ᵐ Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ H : Z × Z → ℝ, Measurable H →
    (∀ z, |H z| ≤ 1) → |(∫ z, H (z.1,F t z.2) ∂s) - ∫ z, H z ∂s| ≤ ε

variable [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    {U : Mixing.System (Multiplicative ℤ) X} {R : Mixing.System (Multiplicative ℤ) Y}
    {T : Mixing.System (Multiplicative ℤ) Z}

/-- Proposition 5.8. For a weakly mixing flow, total-variation continuity
of every limiting graph law along a sequence tending to positive infinity
makes partially rigid systems multipliers of disjointness from the time map.
The time map may more generally be any transformation commuting with the flow. -/
theorem proposition5_8
    (F : ℝ → Z ≃ᵐ Z)
    (hadd : ∀ s t z, F (s+t) z = F s (F t z))
    (hcomm : ∀ t g, F t ∘ T.act g = T.act g ∘ F t)
    (herg : ∀ t, t ≠ 0 → Ergodic (F t) T.measure)
    (hTV : ∀ s, PositiveLimit T s → TVAtZero s F)
    {a : ℝ} (ha : 0 < a) (hseq : PartialRigiditySequence U a)
    (hyz : Mixing.Disjoint R T) {ξ : Measure (X × Y)} (hXY : IsJoining U R ξ) :
    Mixing.Disjoint hXY.system T := by
  have : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  let r : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ)+1)
  have hr : Function.Injective r := by
    intro i j h
    simp [r] at h
    exact h
  let P := {p : Ultrafilter (Multiplicative ℤ) |
    (p : Filter (Multiplicative ℤ)) ≤ positiveTimes}
  refine disjoint_of_vertical_continuity hXY hyz ha hseq (fun i ↦ F (r i))
    (fun i ↦ hcomm (r i)) ?_ P time_dichotomy ?_
  · intro i j hij
    have he : (F (r i)).symm ∘ F (r j) = (F (-r i + r j) : Z → Z) := by
      funext z
      apply (F (r i)).injective
      rw [Function.comp_apply,MeasurableEquiv.apply_symm_apply,
        ← hadd,add_neg_cancel_left]
    rw [he]
    exact herg _ (fun h ↦ hij (hr (neg_add_eq_zero.mp h)))
  · intro p hp s hs
    have : positiveTimes.IsCountablyGenerated := by unfold positiveTimes; infer_instance
    obtain ⟨n,hn,hlim⟩ := graph_limit_sequence T hs positiveTimes hp
    have hf : PositiveLimit T s := ⟨toAdd ∘ n,tendsto_comap.comp hn,hlim⟩
    intro ε hε
    have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact ht.eventually (hTV s hf ε hε)

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowAtoms -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] {S : Mixing.System G X} {p : Ultrafilter G}
    {q r : Measure (X × X)}

theorem vector_limit_conditional (h : S.LimitCoupling p q) {B : Set X} (hB : MeasurableSet B) :
    (fun x ↦ ultrafilterOperator S.koopmanRep p (eventVector S hB) x) =ᵐ[S.measure]
      fun x ↦ ((h.joining.conditionalSecond x).real B : ℂ) := by
  let K := h.joining.conditionalSecond
  have hk : Measurable (fun x ↦ K x B) := K.measurable_coe hB
  have hi : Integrable (fun x ↦ (K x).real B) S.measure :=
    Integrable.of_bound hk.ennreal_toReal.aestronglyMeasurable 1 (Eventually.of_forall
      fun x ↦ by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro _ _ _
    exact ((Lp.memLp (ultrafilterOperator S.koopmanRep p (eventVector S hB))).integrable
      (by norm_num)).integrableOn
  · exact fun _ _ _ ↦ hi.ofReal.integrableOn
  intro A hA _
  have hcoeff := tendsto_ultrafilterOperator_coeff S.koopmanRep p (eventVector S hA)
    (eventVector S hB)
  simp only [koopman_event_coeff] at hcoeff
  have he := tendsto_nhds_unique hcoeff ((Complex.continuous_ofReal.tendsto _).comp
    (h.real_limit hA hB))
  rw [eventVector,L2.inner_indicatorConstLp_one] at he
  rw [he,integral_complex_ofReal]
  apply congrArg Complex.ofReal
  change q.real (A ×ˢ B) = ∫ x in A, (K x B).toReal ∂S.measure
  have hq : S.measure ⊗ₘ K = q := h.joining.compProd_conditionalSecond
  rw [measureReal_def,← hq,Measure.compProd_apply_prod hA hB,integral_toReal hk.aemeasurable
    (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]

/-- Two independent future draws with a common present have
the limiting law associated with the iterated differences. -/
theorem two_draws (h : S.LimitCoupling p q)
    (hr : S.LimitCoupling (inverseUltrafilter p * p) r) :
    r = (h.joining.conditionalSecond ×ₖ h.joining.conditionalSecond) ∘ₘ S.measure := by
  have := hr.joining.probability
  let K := h.joining.conditionalSecond
  apply Measure.ext_prod
  intro A B hA hB
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change r.real (A ×ˢ B) = (((K ×ₖ K) ∘ₘ S.measure) (A ×ˢ B)).toReal
  rw [hr.real_rect hA hB,S.setIntegral_eventLimit _ hA hB,ultrafilterOperator_mul,
    mul_apply_eq_comp,ultrafilterOperator_inverse,
    ContinuousLinearMap.adjoint_inner_right,L2.inner_def,
    Measure.bind_apply (hA.prod hB) (K ×ₖ K).measurable.aemeasurable,
    ← integral_toReal ((K ×ₖ K).measurable_coe (hA.prod hB)).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
  have he : (∫ x, inner ℂ (ultrafilterOperator S.koopmanRep p (eventVector S hA) x)
      (ultrafilterOperator S.koopmanRep p (eventVector S hB) x) ∂S.measure) =
      ∫ x, ((((K ×ₖ K) x) (A ×ˢ B)).toReal : ℂ) ∂S.measure := by
    apply integral_congr_ae
    filter_upwards [vector_limit_conditional h hA,vector_limit_conditional h hB] with x hx hy
    rw [hx,hy,Kernel.prod_apply,Measure.prod_prod,ENNReal.toReal_mul]
    simp [RCLike.inner_apply,Measure.real,K,mul_comm]
  rw [he,integral_complex_ofReal,Complex.ofReal_re]

/-- Proposition 5.11, first step: nonatomic future kernels at every escaping
limit of an ergodic system with no partial rigidity sequence. -/
theorem no_atoms [Countable G] (h : S.LimitCoupling p q) (hp : p ∈ freeUltrafilters G)
    (he : S.IsErgodic)
    (hn : ∀ a, 0 < a → ¬ PartialRigiditySequence S a) :
    ∀ᵐ x ∂S.measure, ∀ y, h.joining.conditionalSecond x {y} = 0 := by
  obtain ⟨r,hr⟩ := S.exists_limitCoupling (inverseUltrafilter p * p)
  have := hr.joining.probability
  have hd : MeasurableSet (diagonal X) := measurableSet_eq_fun measurable_fst measurable_snd
  have hz : r (diagonal X) = 0 := by
    by_contra hne
    have hpos : 0 < r.real (diagonal X) := ENNReal.toReal_pos hne (measure_ne_top _ _)
    apply hn _ hpos
    apply partialRigiditySequence_of_ultrafilter
      (show inverseUltrafilter p * p ∈ freeUltrafilters G from mul_mem_freeUltrafilters hp) hpos.le
    intro A hA
    exact ⟨_,hr.real_limit hA hA,Components.diagonal_bound he hr.joining hA⟩
  let K := h.joining.conditionalSecond
  rw [two_draws h hr,Measure.bind_apply hd (K ×ₖ K).measurable.aemeasurable] at hz
  have ha := (lintegral_eq_zero_iff ((K ×ₖ K).measurable_coe hd)).mp hz
  filter_upwards [ha] with x hx
  intro y
  have hxy : ((K x).prod (K x)) (diagonal X) = 0 := by
    exact (Kernel.prod_apply K K x) ▸ hx
  have hs : ({y} : Set X) ×ˢ {y} ⊆ diagonal X := fun _ h ↦
    (show _ = y from h.1).trans (show _ = y from h.2).symm
  have ht := measure_mono_null hs hxy
  rw [Measure.prod_prod] at ht
  exact (mul_eq_zero.mp ht).elim id id

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowFuture -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open LightMixing.Coupling

variable {G X Y Z W : Type*} [CommGroup G]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    {S : Mixing.System G W} {U : Mixing.System G X} {p : Ultrafilter G}
    {q : Measure (W × W)}

theorem future_kernel (H : FactorMap S U) (hq : S.LimitCoupling p q)
    (K : Kernel X X) [IsMarkovKernel K]
    (hk : U.measure ⊗ₘ K = q.map (Prod.map H.toFun H.toFun)) :
    q.map (Prod.map id H.toFun) =
      S.measure ⊗ₘ K.comap H.toFun H.preserves.measurable := by
  have := hq.joining.probability
  apply Measure.ext_prod
  intro A B hA hB
  have hu : (fun x ↦ ENNReal.ofReal (U.eventLimit p hB x)) =ᵐ[U.measure]
      (fun x ↦ K x B) := by
    apply (withDensity_eq_iff_of_sigmaFinite
      (U.measurable_eventLimit p hB).ennreal_ofReal.aemeasurable
      (K.measurable_coe hB).aemeasurable).mp
    rw [← (hq.factor H).column_eq hB,← hk]
    ext C hC
    rw [column_apply _ hC,Measure.compProd_apply_prod hC hB,withDensity_apply _ hC]
  rw [Measure.map_apply (measurable_id.prodMap H.preserves.measurable) (hA.prod hB),
    Measure.compProd_apply_prod hA hB]
  change q (A ×ˢ (H.toFun ⁻¹' B)) = _
  rw [← column_apply q hA,hq.column_factor H hB,withDensity_apply _ hA]
  apply lintegral_congr_ae
  exact ae_restrict_of_ae (H.preserves.quasiMeasurePreserving.ae_eq_comp hu)

variable [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Y] [Nonempty Z]
    {R : Mixing.System G Y} {T : Mixing.System G Z}
    {r : Measure (Y × Y)} {s : Measure (Z × Z)}

theorem joint_future_kernel (H : FactorMap S (product_isJoining R T).system)
    (hq : S.LimitCoupling p q) (hr : R.LimitCoupling p r) (hs : T.LimitCoupling p s) :
    q.map (Prod.map id H.toFun) =
      S.measure ⊗ₘ (hr.joining.conditionalSecond ∥ₖ hs.joining.conditionalSecond).comap
        H.toFun H.preserves.measurable := by
  have := hq.joining.probability
  apply future_kernel H hq
  let K := hr.joining.conditionalSecond
  let L := hs.joining.conditionalSecond
  apply ext_four
  intro A B C D hA hB hC hD
  rw [Measure.compProd_apply_prod (hA.prod hB) (hC.prod hD),
    product_coefficient (hq.factor H) hr hs hA hB hC hD]
  have hr' : r (A ×ˢ C) = ∫⁻ y in A, K y C ∂R.measure := by
    rw [← Measure.compProd_apply_prod hA hC,show R.measure ⊗ₘ K = r from
      hr.joining.compProd_conditionalSecond]
  have hs' : s (B ×ˢ D) = ∫⁻ z in B, L z D ∂T.measure := by
    rw [← Measure.compProd_apply_prod hB hD,show T.measure ⊗ₘ L = s from
      hs.joining.compProd_conditionalSecond]
  rw [hr',hs']
  change (∫⁻ z in A ×ˢ B, (K ∥ₖ L) z (C ×ˢ D) ∂R.measure.prod T.measure) = _
  simp only [Kernel.parallelComp_apply,Measure.prod_prod]
  rw [← Measure.prod_restrict]
  exact lintegral_prod_mul (K.measurable_coe hC).aemeasurable
    (L.measurable_coe hD).aemeasurable

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowFinite -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G X Y Z : Type*} [CommGroup G] [Countable G]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    {U : Mixing.System G X} {R : Mixing.System G Y} {T : Mixing.System G Z}

omit [Nonempty X] in
/-- A joining with a partially rigid system and an independent YZ
marginal gives zero mass to every measurable set with countable
vertical sections. No ergodicity of the joining itself is needed. -/
theorem countable_sections_null
    (he : T.IsErgodic) (hn : ∀ a, 0 < a → ¬ PartialRigiditySequence T a)
    {ξ : Measure (X × Y)} (hXY : IsJoining U R ξ)
    {μ : Measure ((X × Y) × Z)} (h : IsJoining hXY.system T μ)
    (hyz : μ.map (Prod.map Prod.snd id) = R.measure.prod T.measure)
    {a : ℝ} (ha : 0 < a) (hseq : PartialRigiditySequence U a)
    {D : Set ((X × Y) × Z)} (hD : MeasurableSet D)
    (hc : ∀ u, (Prod.mk u ⁻¹' D).Countable) : μ D = 0 := by
  have := h.probability
  obtain ⟨p,hfree,hp⟩ := partialRigidityUltrafilter_of_sequence _ hseq
  let A := hXY.fstFactor.comp h.fstFactor
  let H : FactorMap h.system (product_isJoining R T).system :=
    ⟨Prod.map Prod.snd id, ⟨measurable_snd.prodMap measurable_id,hyz⟩, fun _ ↦ rfl⟩
  obtain ⟨q,hq⟩ := h.system.exists_limitCoupling p
  obtain ⟨r,hr⟩ := R.exists_limitCoupling p
  obtain ⟨s,hs⟩ := T.exists_limitCoupling p
  have hdom := mixed_law_domination A hq hp chooseMixed chooseMixed_measurable
    (fun z hz ↦ Prod.ext (Prod.ext hz rfl) rfl) D hD
  let K := hr.joining.conditionalSecond
  let L := hs.joining.conditionalSecond
  let M : ((X × Y) × Z) × (Y × Z) → (X × Y) × Z :=
    fun z ↦ ((z.1.1.1,z.2.1),z.2.2)
  have hm : Measurable M := by unfold M; fun_prop
  have hq' : q.map chooseMixed =
      (μ ⊗ₘ (K ∥ₖ L).comap H.toFun H.preserves.measurable).map M := by
    have hx := congrArg (fun v ↦ Measure.map M v) (joint_future_kernel H hq hr hs)
    rw [Measure.map_map hm (measurable_id.prodMap H.preserves.measurable)] at hx
    exact hx
  have hz : q.map chooseMixed D = 0 := by
    rw [hq',Measure.map_apply hm hD,Measure.compProd_apply (hm hD)]
    apply (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (hm hD))).mpr
    filter_upwards [h.snd.quasiMeasurePreserving.ae (no_atoms hs hfree he hn)] with w hw
    change (K ∥ₖ L) (w.1.2,w.2) (Prod.mk w ⁻¹' (M ⁻¹' D)) = 0
    rw [Kernel.parallelComp_apply,Measure.prod_apply (measurable_prodMk_left (hm hD))]
    refine le_antisymm ?_ bot_le
    rw [← lintegral_zero (μ := K w.1.2)]
    apply lintegral_mono
    intro y
    change L w.2 (Prod.mk (w.1.1,y) ⁻¹' D) ≤ 0
    exact ((measure_null_iff_singleton (hc _)).mpr (fun z _ ↦ hw z)).le
  by_contra hne
  have hpos : 0 < a * μ.real D := mul_pos ha (ENNReal.toReal_pos hne (measure_ne_top _ _))
  exact (lt_of_lt_of_le hpos hdom).ne' (by rw [measureReal_def,hz,ENNReal.toReal_zero])

variable {V : Type*} [MeasurableSpace V]

omit [Nonempty Z] in
/-- Countable sections can be chosen canonically by testing singleton masses. -/
theorem kernel_atomic_section (K : Kernel V Z) [IsMarkovKernel K] :
    MeasurableSet {u : V × Z | 0 < K u.1 {u.2}} ∧
    ∀ v, (Prod.mk v ⁻¹' {u : V × Z | 0 < K u.1 {u.2}}).Countable := by
  constructor
  · let E := {u : (V × Z) × Z | u.1.2 = u.2}
    have he : MeasurableSet E :=
      measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_snd
    have hm := Kernel.measurable_kernel_prodMk_left
      (κ := K.comap Prod.fst measurable_fst) he
    have hx (u : V × Z) : Prod.mk u ⁻¹' E = {u.2} := by ext; simp [E,eq_comm]
    simp_rw [hx] at hm
    exact measurableSet_lt measurable_const hm
  · intro v
    exact Measure.countable_meas_level_set_pos (μ := K v) (g := id) measurable_id

omit [StandardBorelSpace Z] [Nonempty Z] in
theorem atomic_section_of_countable [MeasurableSingletonClass Z] (ν : Measure Z)
    (h : ∃ c : Set Z, c.Countable ∧ ∀ᵐ z ∂ν, z ∈ c) :
    ∀ᵐ z ∂ν, 0 < ν {z} := by
  obtain ⟨c,hc,ha⟩ := h
  have hz : ν {z ∈ c | ¬ 0 < ν {z}} = 0 :=
    (measure_null_iff_singleton (hc.mono (show {z ∈ c | ¬ 0 < ν {z}} ⊆ c from fun _ h ↦ h.1))).mpr
      fun _ h ↦ nonpos_iff_eq_zero.mp (not_lt.mp h.2)
  filter_upwards [ha,measure_eq_zero_iff_ae_notMem.mp hz] with z hz h'
  exact Classical.byContradiction fun h ↦ h' ⟨hz,h⟩

/-- Proposition 5.11 for every joining to which the finite-extension
alternative applies. Countable conditional support is already impossible. -/
theorem criterion_of_countable_extension
    (he : T.IsErgodic) (hn : ∀ a, 0 < a → ¬ PartialRigiditySequence T a)
    {ξ : Measure (X × Y)} (hXY : IsJoining U R ξ)
    {μ : Measure ((X × Y) × Z)} (h : IsJoining hXY.system T μ)
    (hyz : Mixing.Disjoint R T)
    {a : ℝ} (ha : 0 < a) (hseq : PartialRigiditySequence U a)
    (hfe : μ ≠ ξ.prod T.measure → ∀ᵐ u ∂ξ, ∃ c : Set Z, c.Countable ∧
      ∀ᵐ z ∂h.conditionalSecond u, z ∈ c) : μ = ξ.prod T.measure := by
  by_contra hne
  have := h.probability
  let K := h.conditionalSecond
  let D := {u : (X × Y) × Z | 0 < K u.1 {u.2}}
  obtain ⟨hd,hc⟩ := kernel_atomic_section K
  let I : FactorMap T T := ⟨id,MeasurePreserving.id _,fun _ ↦ rfl⟩
  have hprod := hyz _ (h.map hXY.sndFactor I)
  have hz : μ D = 0 := countable_sections_null he hn hXY h hprod ha hseq hd hc
  have hu : ∀ᵐ z ∂μ, z ∈ D := by
    have hq : ξ ⊗ₘ K = μ := h.compProd_conditionalSecond
    rw [← hq]
    apply Measure.ae_compProd_of_ae_ae hd
    filter_upwards [hfe hne] with u hu
    exact atomic_section_of_countable (K u) hu
  obtain ⟨z,hz₁,hz₂⟩ := (hu.and (measure_eq_zero_iff_ae_notMem.mp hz)).exists
  exact hz₂ hz₁


omit [Countable G] [Nonempty X] [Nonempty Z] [StandardBorelSpace X]
  [StandardBorelSpace Z] in
/-- A factor of an ergodic joining is ergodic. -/
theorem ergodic_factor (H : FactorMap U T) (he : U.IsErgodic) : T.IsErgodic := by
  intro A hA h
  have hp (g : G) : U.act g ⁻¹' (H.toFun ⁻¹' A) =ᵐ[U.measure] H.toFun ⁻¹' A := by
    rw [← preimage_comp,H.equivariant,preimage_comp]
    exact H.preserves.quasiMeasurePreserving.ae_eq_comp (h g)
  rw [eventuallyEmptyOrUniv_iff]
  rcases eventuallyEmptyOrUniv_iff.mp (he _ (H.preserves.measurable hA) hp) with h' | h'
  · left
    rw [← H.preserves.map_eq]
    exact (ae_map_iff H.preserves.measurable.aemeasurable hA).mpr h'
  · right
    rw [← H.preserves.map_eq]
    exact (ae_map_iff H.preserves.measurable.aemeasurable hA.compl).mpr h'

/-- The ergodic-joining case of Proposition 5.11, with the finite
conditional support assumption only on nonproduct ergodic joinings. -/
theorem proposition5_11_ergodic
    (he : T.IsErgodic) (hn : ∀ a, 0 < a → ¬ PartialRigiditySequence T a)
    {ξ : Measure (X × Y)} (hXY : IsJoining U R ξ)
    {μ : Measure ((X × Y) × Z)} (h : IsJoining hXY.system T μ)
    (hj : h.system.IsErgodic) (hyz : Mixing.Disjoint R T)
    {a : ℝ} (ha : 0 < a) (hseq : PartialRigiditySequence U a)
    (hfe : hXY.system.IsErgodic → ∀ ν (j : IsJoining hXY.system T ν),
      j.system.IsErgodic → ν ≠ ξ.prod T.measure → ∀ᵐ u ∂ξ,
        ∃ c : Finset Z, ∀ᵐ z ∂j.conditionalSecond u, z ∈ c) :
    μ = ξ.prod T.measure := by
  apply criterion_of_countable_extension he hn hXY h hyz ha hseq
  intro hne
  filter_upwards [hfe (ergodic_factor h.fstFactor hj) _ h hj hne] with u hu
  obtain ⟨c,hc⟩ := hu
  exact ⟨c,c.countable_toSet,hc⟩

end LightMixing.Flow
end
end

/-! ## LightMixing.RankFieldAlphabet -/

/-! # The chosen finite fields for every integer degree -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint




def alphabet (n : ℕ) (i : n.primeFactors) : Alphabet := by
  have hi := Nat.mem_primeFactors.mp i.property
  let _ : Fact (Nat.Prime i.val) := ⟨hi.1⟩
  have he : n.factorization i.val ≠ 0 :=
    (hi.1.factorization_pos_of_dvd hi.2.2 hi.2.1).ne'
  let F := GaloisField i.val (n.factorization i.val)
  let _ : Fintype F := Fintype.ofFinite _
  refine ⟨i.val ^ n.factorization i.val,one_lt_pow₀ hi.1.one_lt he,F,inferInstance,
    Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
  exact (GaloisField.card _ _ he).symm

theorem alphabet_size (n : ℕ) (i : n.primeFactors) :
    (alphabet n i).q = i.val ^ n.factorization i.val := rfl

theorem alphabet_order {n : ℕ} (h : 0 < n) :
    (∏ i, (alphabet n i).q) = n := by
  simp_rw [alphabet_size]
  rw [Finset.prod_coe_sort n.primeFactors (fun i ↦ i ^ n.factorization i)]
  exact (Nat.prod_primeFactors_pow_factorization h.ne').symm

theorem alphabet_pairwise (n : ℕ) :
    Pairwise fun i j ↦ Nat.Coprime (alphabet n i).q (alphabet n j).q := by
  intro i j hne
  rw [alphabet_size,alphabet_size]
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
    (Nat.prime_of_mem_primeFactors j.property) |>.mpr (mt Subtype.ext hne)).pow _ _

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.RankFieldCylinders -/

/-! # Cylinder tests in the odometer extension -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]

variable {r : I → Alphabet} {A B : Set (Space r)}

def Prefix (A : Set (Space r)) (m : ℕ) : Prop :=
  ∀ z w : Space r, res z.1 m = res w.1 m → z.2 = w.2 → (z ∈ A ↔ w ∈ A)

omit [Fintype I] in
theorem Prefix.mono {m n : ℕ} (h : Prefix A m) (hle : m ≤ n) : Prefix A n :=
  fun z w hres ↦ h z w (res_pred hle hres)

def cylinders (r : I → Alphabet) : Set (Set (Space r)) :=
  {A | MeasurableSet A ∧ ∃ n, Prefix A n}

omit [Fintype I] in
theorem cylinders_pi (r : I → Alphabet) : IsPiSystem (cylinders r) := by
  rintro A ⟨hA,m,hm⟩ B ⟨hB,n,hn⟩ _
  refine ⟨hA.inter hB,max m n,?_⟩
  intro z w h h'
  exact and_congr ((hm.mono (le_max_left _ _)) z w h h') ((hn.mono (le_max_right _ _)) z w h h')

omit [Fintype I] in
theorem cylinders_univ (r : I → Alphabet) : univ ∈ cylinders r :=
  ⟨MeasurableSet.univ,0,fun _ _ _ _ ↦ iff_of_true trivial trivial⟩

omit [Fintype I] in
theorem cylinders_generate (r : I → Alphabet) :
    (inferInstance : MeasurableSpace (Space r)) = MeasurableSpace.generateFrom (cylinders r) := by
  apply le_antisymm
  swap
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    exact hs.1
  let ambient := (inferInstance : MeasurableSpace (Space r))
  let m := MeasurableSpace.generateFrom (cylinders r)
  have hc (i : I) (n : ℕ) : @Measurable _ _ m _ (fun z : Space r ↦ (z.1 i).val n) := by
    intro A hA
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨((measurable_pi_apply n).comp
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst))) hA,
      n,fun z w h _ ↦ ?_⟩
    change (z.1 i).val n ∈ A ↔ (w.1 i).val n ∈ A
    rw [show (z.1 i).val n = (w.1 i).val n from ZMod.val_injective _ (congrFun h i)]
  have hf : @Measurable _ _ m _ (Prod.fst : Space r → K r) := by
    apply @Measurable.of_eval _ _ _ m
    intro i
    exact (@Measurable.of_eval _ _ _ m _ _ (hc i)).subtype_mk
  have hs : @Measurable _ _ m _ (Prod.snd : Space r → Colour r) := by
    intro B hB
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨measurable_snd hB,0,fun z w _ h ↦ by change z.2 ∈ B ↔ w.2 ∈ B; rw [h]⟩
  have hid : @Measurable _ _ m ambient (id : Space r → Space r) := hf.prodMk hs
  simpa only [measurable_iff_comap_le,MeasurableSpace.comap_id] using hid

/-- On two prefix events the output fibre may be translated arbitrarily
without changing the coefficient, once the displacement exceeds the prefix. -/
theorem cylinder_refresh {a : ℤ} {m : ℕ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (ha : order r ^ m ≤ a.natAbs)
    (h₁ : Prefix A m) (h₂ : Prefix B m) (c : Colour r) :
    (mass r).real (A ∩ skew a ⁻¹' B) =
      (mass r).real (A ∩ skew a ⁻¹' (translate 0 c ⁻¹' B)) := by
  let F := Prod.map (refresh a c) (id : Colour r → Colour r)
  have hp : MeasurePreserving F (mass r) (mass r) :=
    (refresh_preserves _ _).prod (MeasurePreserving.id _)
  rw [← hp.measureReal_preimage (hA.inter ((skew_preserves a).measurable hB)).nullMeasurableSet]
  apply measureReal_congr
  rw [eventuallyEqSet_iff]
  filter_upwards [(projection r).preserves.quasiMeasurePreserving.ae ae_regular] with z hz
  obtain ⟨he,hj⟩ := refresh_spec (x := z.1) hz ha c
  refine and_congr (h₁ (F z) z he rfl) (h₂ (skew a (F z)) (translate 0 c (skew a z)) ?_ ?_)
  · change res (embed r a + refresh a c z.1) m = res (0 + (embed r a + z.1)) m
    rw [zero_add]
    exact shift_res_pred a he
  · change jump a (refresh a c z.1) + z.2 = c + (jump a z.1 + z.2)
    rw [hj]
    abel

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.RankFieldLimit -/

/-! # Computing every escaping limit of the finite-field product -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]

variable {r : I → Alphabet} {A B : Set (Space r)} {p : Ultrafilter Z}

omit [Fintype I] in
theorem res_add_congr {x y : K r} {m : ℕ} (he : res x m = res y m) (z : K r) :
    res (x + z) m = res (y + z) m := by
  funext i
  change ((x i).val m + (z i).val m).val = ((y i).val m + (z i).val m).val
  rw [show (x i).val m = (y i).val m from ZMod.val_injective _ (congrFun he i)]

theorem cylinder_sum {a : ℤ} {m : ℕ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : Prefix B m) (k : K r) (he : res (embed r a) m = res k m) :
    (∑ c : Colour r, (mass r).real (A ∩ skew a ⁻¹' (translate 0 c ⁻¹' B))) =
      ∑ c : Colour r, (mass r).real (A ∩ translate k c ⁻¹' B) := by
  let L := fun c : Colour r ↦ A ∩ skew a ⁻¹' (translate 0 c ⁻¹' B)
  let R := fun c : Colour r ↦ A ∩ translate k c ⁻¹' B
  have HI (C : Colour r → Set (Space r)) (hc : ∀ c, MeasurableSet (C c)) :
      (∑ c, (mass r).real (C c)) =
        ∫ x, ∑ c, (C c).indicator (fun _ ↦ (1 : ℝ)) x ∂mass r := by
    rw [integral_finsetSum _ (fun i _ ↦ (integrable_const _).indicator (hc i))]
    simp only [integral_indicator (hc _),setIntegral_const,smul_eq_mul,mul_one]
  rw [HI L (fun c ↦ hA.inter ((skew_preserves _).measurable ((translate _ c).measurable hB))),
    HI R (fun c ↦ hA.inter ((translate _ c).measurable hB))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  refine Fintype.sum_equiv (Equiv.addRight (jump a z.1)) _ _ ?_
  intro c
  have hc : z ∈ L c ↔ z ∈ R (c + jump a z.1) := by
    refine and_congr Iff.rfl (h (translate 0 c (skew a z)) (translate k (c + jump a z.1) z) ?_ ?_)
    · change res (0 + (embed r a + z.1)) m = res (k + z.1) m
      rw [zero_add]
      exact res_add_congr he _
    · exact (add_assoc _ _ _).symm
  change (L c).indicator _ z = (R (c + jump a z.1)).indicator _ z
  simp only [Set.indicator,hc]

theorem displacement_large (hp : p ∈ freeUltrafilters Z) (b : ℕ) :
    ∀ᶠ g in (p : Filter Z), b ≤ g.toAdd.natAbs := by
  apply (show (p : Filter Z) ≤ Filter.cofinite from hp)
  apply Set.Finite.subset ((finite_Icc (-(b : ℤ)) b).image Multiplicative.ofAdd)
  intro g hg
  change ¬ b ≤ g.toAdd.natAbs at hg
  exact ⟨g.toAdd,mem_Icc.mpr (by omega),rfl⟩

def Matches (p : Ultrafilter Z) (k : K r) : Prop :=
  ∀ m, ∀ᶠ g in (p : Filter Z), res (embed r g.toAdd) m = res k m

theorem exists_match (p : Ultrafilter Z) (r : I → Alphabet) :
    ∃ k : K r, Matches p k := by
  let f := fun g : Z ↦ embed r g.toAdd
  refine ⟨Ultrafilter.extend f p,fun m ↦ ?_⟩
  have ht := ((res_cont r m).tendsto _).comp (tendsto_ultrafilterExtend f p)
  rw [nhds_discrete] at ht
  exact tendsto_pure.mp ht

/-- All the escaping limits are equal-weight sums of the r translations
over the corresponding limiting rotation. -/
theorem rectangle_limit (hp : p ∈ freeUltrafilters Z) {k : K r} (hk : Matches p k) :
    FiniteRectangleLimit (system r) p (fun _ : Colour r ↦ (order r : ℝ)⁻¹) (fun c ↦ translate k c) := by
  apply finiteRectangleLimit_of_pi (system r) (cylinders r) (cylinders_pi r)
    (cylinders_generate r) (cylinders_univ r) p _ (translate k) (translate_preserves k)
  rintro A ⟨hA,m,h₁⟩ B ⟨hB,n,h₂⟩
  let d := max m n
  have h₁' := h₁.mono (show m ≤ d from le_max_left _ _)
  have h₂' := h₂.mono (show n ≤ d from le_max_right _ _)
  apply tendsto_const_nhds.congr'
  filter_upwards [hk d,displacement_large hp (order r ^ d)] with g he ha
  change (∑ c, (order r : ℝ)⁻¹ * (mass r).real (A ∩ translate k c ⁻¹' B)) =
    (mass r).real (A ∩ skew g.toAdd ⁻¹' B)
  rw [← Finset.mul_sum,← cylinder_sum hA hB h₂' k he]
  simp_rw [← cylinder_refresh hA hB ha h₁' h₂']
  have hr : (order r : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (order r))
  rw [Finset.sum_const,Finset.card_univ,card r,nsmul_eq_mul,inv_mul_cancel_left₀ hr]

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.RankFieldMatches -/

/-! # Chinese remainders and matching arbitrary base rotations -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]


variable {r : I → Alphabet}

def Independent (r : I → Alphabet) := Pairwise fun i j ↦ Nat.Coprime (r i).q (r j).q

theorem simultaneous (h : Independent r) (k : K r) (n : ℕ) :
    ∃ a : ℕ, order r ^ n ≤ a ∧ res (embed r a) n = res k n := by
  let s (i : I) := size (r i) n
  have hc : Set.Pairwise (↑(Finset.univ : Finset I) : Set I)
      (fun i j ↦ Nat.Coprime (s i) (s j)) := by
    intro i _ j _ hne
    simp only [s,size_eq_pow]
    exact ((h hne).pow_left _).pow_right _
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset (res k n) s Finset.univ
    (fun i _ ↦ (size_pos (r i) n).ne') hc
  refine ⟨order r ^ n + a,Nat.le_add_right _ _,?_⟩
  funext i
  change FieldDigits.res (FieldDigits.embed (r i) ↑(order r ^ n + a)) n = FieldDigits.res (k i) n
  apply Int.natCast_inj.mp
  rw [res_embed,← Int.natCast_emod,Nat.add_mod,Nat.mod_eq_zero_of_dvd (size_dvd r i n),
    zero_add,Nat.mod_mod]
  have he : a % size (r i) n = FieldDigits.res (k i) n % size (r i) n := ha i (Finset.mem_univ i)
  rw [he,Nat.mod_eq_of_lt (res_lt _ _)]

def atHeight (f : ℕ → ℕ) (n : ℕ) : Z := Multiplicative.ofAdd (f n : ℤ)

theorem escapes [Nonempty I] {f : ℕ → ℕ} (hf : ∀ n, order r ^ n ≤ f n) :
    Tendsto (atHeight f) atTop Filter.cofinite := by
  let e := fun n : ℕ ↦ Multiplicative.ofAdd (n : ℤ)
  have he : Function.Injective e := fun i j h ↦ Int.natCast_inj.mp (Multiplicative.ofAdd.injective h)
  have ht : Tendsto e atTop Filter.cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact he.tendsto_cofinite
  exact ht.comp (tendsto_atTop_mono hf (tendsto_pow_atTop_atTop_of_one_lt (order_gt r)))

theorem realize_match [Nonempty I] (h : Independent r) (k : K r) :
    ∃ p ∈ freeUltrafilters Z, Matches p k := by
  choose f hf he using simultaneous h k
  obtain ⟨q,hq⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  refine ⟨q.map (atHeight f),?_,?_⟩
  · change (q.map (atHeight f) : Filter Z) ≤ Filter.cofinite
    rw [Ultrafilter.coe_map]
    exact (escapes hf).mono_left hq
  · intro m
    rw [Ultrafilter.coe_map,eventually_map]
    apply (eventually_ge_atTop m).filter_mono hq |>.mono
    intro n hn
    exact res_pred hn (he n)

def powers (r : I → Alphabet) := atHeight (fun n ↦ order r ^ n)

theorem powers_match {q : Ultrafilter ℕ} (hq : (q : Filter ℕ) ≤ atTop) :
    Matches (q.map (powers r)) (0 : K r) := by
  intro m
  rw [Ultrafilter.coe_map,eventually_map]
  apply (eventually_ge_atTop m).filter_mono hq |>.mono
  intro n hn
  apply res_pred hn
  funext i
  change FieldDigits.res (FieldDigits.embed (r i) ↑(order r ^ n)) n = FieldDigits.res (0 : FieldDigits.K (r i)) n
  apply Int.natCast_inj.mp
  rw [res_embed,← Int.natCast_emod,Nat.mod_eq_zero_of_dvd (size_dvd r i n)]
  simp [FieldDigits.res]

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.RankFieldSupport -/

/-! # Sharpness over the exact support factor -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]

variable {r : I → Alphabet} {A : Set (Space r)} {p : Ultrafilter Z}

theorem operator_limit (hp : p ∈ freeUltrafilters Z) {k : K r} (hk : Matches p k) :
    ∀ f, ultrafilterOperator (system r).koopmanRep p f =
      ∑ c, (order r : ℝ)⁻¹ • Lp.compMeasurePreserving (translate k c) (translate_preserves _ _) f :=
  (rectangle_limit hp hk).operator (translate_preserves k)

theorem event_fixed (hp : p ∈ freeUltrafilters Z) (hA : MeasurableSet A) (v : Colour r) :
    (system r).eventLimit p hA ∘ translate 0 v =ᵐ[mass r] (system r).eventLimit p hA := by
  obtain ⟨k,hk⟩ := exists_match p r
  have h := eventLimit_polynomial (system r) p Finset.univ (fun _ ↦ (order r : ℝ)⁻¹)
    (fun i ↦ translate k i) (translate_preserves k) (operator_limit hp hk) hA
  filter_upwards [h,(translate_preserves 0 v).quasiMeasurePreserving.ae h] with z hz ht
  rw [Function.comp_apply, ht,hz]
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ ?_
  intro c
  have he : translate k c (translate 0 v z) = translate k (c + v) z := by
    change (k + (0 + z.1), c + (v + z.2)) = (k + z.1, c + v + z.2)
    rw [zero_add,add_assoc]
  rw [he]
  rfl

variable [Nonempty I]

theorem base_support (r : I → Alphabet) :
    @Measurable (Space r) (K r) ((system r).supportSigma (freeUltrafilters Z)) _ Prod.fst := by
  intro B hB
  obtain ⟨q,hq⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  have hp : q.map (powers r) ∈ freeUltrafilters Z := by
    change (q.map (powers r) : Filter Z) ≤ cofinite
    rw [Ultrafilter.coe_map]
    exact (escapes (r := r) (f := fun n ↦ order r ^ n) (fun _ ↦ le_rfl)).mono_left hq
  have hk := powers_match (r := r) hq
  have h := supportSigma_measurableSet_hit (system r) _ hp Finset.univ (fun _ ↦ (order r : ℝ)⁻¹)
    (fun _ _ ↦ by have := NeZero.pos (order r); positivity) (fun i ↦ translate 0 i)
    (translate_preserves 0) (operator_limit hp hk) (measurable_fst hB)
  have he : {z : Space r | ∃ i ∈ (Finset.univ : Finset (Colour r)),
      translate 0 i z ∈ Prod.fst ⁻¹' B} = Prod.fst ⁻¹' B := by
    ext z
    simp only [mem_ofPred_eq,mem_preimage,Finset.mem_univ,true_and]
    change (∃ _ : Colour r, 0 + z.1 ∈ B) ↔ z.1 ∈ B
    simp
  rwa [he] at h

/-- The whole support σ-algebra agrees with the pullback from the odometer
after adjoining null sets. -/
theorem support_iff (hA : MeasurableSet A) :
    MeasurableSet[(system r).supportSigma (freeUltrafilters Z)] A ↔
      ∃ B : Set (K r), MeasurableSet B ∧ A =ᵐ[mass r] Prod.fst ⁻¹' B := by
  constructor
  · intro hs
    have h (v : Colour r) := supportSigma_fixed_by (T := system r) _ (translate 0 v)
      (translate_preserves 0 v) (fun _ hp _ hB ↦ event_fixed hp hB v) A hs
    refine ⟨(fun x ↦ (x,0)) ⁻¹' A,measurable_prodMk_right hA,?_⟩
    rw [eventuallyEqSet_iff]
    filter_upwards [ae_all_iff.mpr h] with z hz
    have he := (hz (-z.2)).symm
    change (z ∈ A ↔ (0 + z.1,-z.2 + z.2) ∈ A) at he
    rw [zero_add,neg_add_cancel] at he
    exact he
  · rintro ⟨B,hB,he⟩
    exact (system r).supportSigma_measurableSet_of_ae_eq _ hA (base_support r hB) he

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.RankFieldErgodic -/

/-! # Ergodicity of the finite-field product -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]

variable {r : I → Alphabet}

/-- The limiting sums make any invariant set invariant under all
translations of the product group. Fubini then gives ergodicity. -/
theorem ergodic [Nonempty I] (hcop : Independent r) : (system r).IsErgodic := by
  intro A hA hinv
  have h (g : Space r) : ∀ᵐ x ∂mass r, g + x ∈ A → x ∈ A := by
    obtain ⟨p,hp,hk⟩ := realize_match hcop g.1
    have h₁ := eventLimit_of_fixed (T := system r) (p := p) hA (Eventually.of_forall hinv)
    have h₂ := eventLimit_polynomial (system r) p Finset.univ (fun _ ↦ (order r : ℝ)⁻¹)
      (fun i ↦ translate g.1 i) (translate_preserves g.1) (operator_limit hp hk) hA
    have hw : ∀ _ : Colour r, 0 < (order r : ℝ)⁻¹ := fun _ ↦ by have := NeZero.pos (order r); positivity
    filter_upwards [h₁.symm.trans h₂] with x hx hg
    have hv := (degree_hit_iff (fun _ ↦ (order r : ℝ)⁻¹) hw (fun i ↦ translate g.1 i) A x).mpr
      ⟨g.2,hg⟩
    by_contra ha
    rw [← hx,indicator_of_notMem ha] at hv
    exact (lt_irrefl _ hv)
  have hm : MeasurableSet {z : Space r × Space r | z.1 + z.2 ∈ A → z.2 ∈ A} := by
    have he : {z : Space r × Space r | z.1 + z.2 ∈ A → z.2 ∈ A} =
        ((fun z ↦ z.1 + z.2) ⁻¹' A)ᶜ ∪ Prod.snd ⁻¹' A := by ext; simp [imp_iff_not_or]
    rw [he]
    exact ((measurable_fst.add measurable_snd) hA).compl.union (measurable_snd hA)
  have hh : ∀ᵐ x ∂mass r, ∀ᵐ g ∂mass r, g + x ∈ A → x ∈ A :=
    (Measure.ae_ae_comm (p := fun g x ↦ g + x ∈ A → x ∈ A) hm).mp (Eventually.of_forall h)
  rw [eventuallyEmptyOrUniv_iff]
  by_cases ha : ∀ᵐ y ∂mass r, y ∉ A
  · exact Or.inr ha
  left
  filter_upwards [hh] with x hx
  by_contra hn
  apply ha
  have hp : MeasurePreserving (fun g ↦ g + x) (mass r) (mass r) :=
    (base_right r x.1).prod (measurePreserving_add_right (colours r) x.2)
  rw [← hp.map_eq]
  exact (ae_map_iff hp.measurable.aemeasurable hA.compl).mpr (hx.mono fun g hg h ↦ hn (hg h))

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.RankFieldFibre -/

/-! # Exact degree of the finite-field product extension -/

section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]

variable (r : I → Alphabet)

/-- Almost every canonical conditional probability is supported by its own
fibre and has mass 1/r at each colour. -/
theorem projection_conditional :
    ∀ᵐ x ∂law r, (∀ᵐ z ∂(projection r).conditionalKernel x, z.1 = x) ∧
      ∀ v : Colour r, (projection r).conditionalKernel x {(x,v)} = (order r : ℝ≥0∞)⁻¹ := by
  let C (v : Colour r) : Set (Space r) := Prod.snd ⁻¹' {v}
  have hc (v : Colour r) : MeasurableSet (C v) := measurable_snd (measurableSet_singleton _)
  have he (v : Colour r) : (fun x ↦ (projection r).conditionalKernel x (C v)) =ᵐ[law r]
      fun _ ↦ (order r : ℝ≥0∞)⁻¹ := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      ((projection r).conditionalKernel.measurable_coe (hc v)) measurable_const ?_
    intro A hA _
    change (∫⁻ x in A, (projection r).conditionalKernel x (C v) ∂(odometer r).measure) = _
    rw [← Measure.compProd_apply_prod hA (hc v),(projection r).compProd_conditionalKernel,
      coordinateGraph,Measure.map_apply (show Measurable (fun z ↦ ((projection r).toFun z,z)) from
        (projection r).preserves.measurable.prodMk measurable_id) (hA.prod (hc v)),setLIntegral_const]
    change mass r (A ×ˢ {v}) = _
    rw [mass,Measure.prod_prod,fibre_atom,mul_comm]
  filter_upwards [(projection r).ae_conditionalKernel_fibre, ae_all_iff.mpr he] with x hx h
  change ∀ᵐ z ∂(projection r).conditionalKernel x, z.1 = x at hx
  refine ⟨hx,fun v ↦ (measure_congr ?_).trans (h v)⟩
  rw [eventuallyEqSet_iff]
  filter_upwards [hx] with z hz
  simp [C,Prod.ext_iff,hz]

theorem degree_exact :
    ∀ᵐ x ∂law r, ∃ D : Finset (Space r), D.card = order r ∧
      (∀ᵐ z ∂(projection r).conditionalKernel x, z ∈ D) ∧
      ∀ z ∈ D, (projection r).toFun z = x ∧
        (projection r).conditionalKernel x {z} = (order r : ℝ≥0∞)⁻¹ := by
  filter_upwards [projection_conditional r] with x hx
  let e : Colour r ↪ Space r := ⟨fun v ↦ (x,v),fun _ _ h ↦ congrArg Prod.snd h⟩
  refine ⟨Finset.univ.map e,by rw [Finset.card_map,Finset.card_univ,card r],?_,?_⟩
  · filter_upwards [hx.1] with z hz
    exact Finset.mem_map.mpr ⟨z.2,Finset.mem_univ _,Prod.ext hz.symm rfl⟩
  · intro z hz
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hz
    exact ⟨rfl,hx.2 v⟩

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.RankFieldSharp -/

/-! # The finite-field sharpness construction for all positive degrees -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]


variable {r : I → Alphabet} [Nonempty I]

theorem base_ergodic (h : Independent r) : (odometer r).IsErgodic :=
  Flow.ergodic_factor (projection r) (ergodic h)

theorem sharp (h : Independent r) : SharpDegree (order r) := by
  obtain ⟨p,hp,hk⟩ := realize_match h (0 : K r)
  refine ⟨Space r,K r,Colour r,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,system r,odometer r,projection r,
    card r,ergodic h,⟨p,hp,translate 0,translate_preserves 0,
      operator_limit hp hk⟩,base_support r,?_,degree_exact r⟩
  exact fun A hA ↦ (support_iff ((system r).supportSigma_le _ A hA)).mp hA

/-- For n ≥ 2 we use one labelled finite field for each exact prime power
dividing n. The singleton handles degree one. -/
theorem sharpness_by_finite_fields (n : ℕ) (hn : 0 < n) : SharpDegree n := by
  by_cases h : n = 1
  · rw [h]; exact sharpDegree_one
  have hne := Nat.nonempty_primeFactors.mpr (show 1 < n by omega)
  let _ : Nonempty n.primeFactors := hne.to_subtype
  have he : order (alphabet n) = n := alphabet_order hn
  exact he ▸ sharp (r := alphabet n) (alphabet_pairwise n)

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.RankFieldWOT -/

/-! # Escaping limits, coefficient mixing and rigidity -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]


variable {r : I → Alphabet}

theorem shift_comp (k : K r) (c : Colour r) (f : L2 r) :
    shift k 0 (shift 0 c f) = shift k c f := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (translate_preserves k 0)).trans ?_
  refine ((translate_preserves k 0).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving f (translate_preserves 0 c))).trans ?_
  apply EventuallyEq.trans _ (Lp.coeFn_compMeasurePreserving f (translate_preserves k c)).symm
  apply Eventually.of_forall
  intro z
  change f (0 + (k + z.1), c + (0 + z.2)) = f (k + z.1,c + z.2)
  rw [zero_add,zero_add]

theorem shift_zero (f : L2 r) : shift 0 0 f = f := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (translate_preserves 0 0)).trans ?_
  apply Eventually.of_forall
  intro z
  change f (0 + z.1, 0 + z.2) = f z
  rw [zero_add,zero_add]

theorem operator_average {p : Ultrafilter Z} (hp : p ∈ freeUltrafilters Z)
    {k : K r} (hk : Matches p k) (f : L2 r) :
    ultrafilterOperator (system r).koopmanRep p f = shift k 0 (average f) := by
  refine (operator_limit hp hk f).trans ?_
  rw [average,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro c _
  have he : shift k 0 ((order r : ℝ)⁻¹ • shift 0 c f) =
      (order r : ℝ)⁻¹ • shift k 0 (shift 0 c f) :=
    (shift k 0).toContinuousLinearMap.map_smul_of_tower _ _
  rw [he,shift_comp]
  rfl

/-- Mixing against arbitrary L² vectors on the full orthogonal complement of the base. -/
theorem mixing_added (f : L2 r)
    (h : ∀ g : Lp ℂ 2 (law r), inner ℂ (lift g) f = 0) (v : L2 r) :
    Tendsto (fun a ↦ inner ℂ v ((system r).koopmanRep a f)) Filter.cofinite (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro p hp
  obtain ⟨k,hk⟩ := exists_match p r
  have hlim := tendsto_ultrafilterOperator_coeff (system r).koopmanRep p v f
  have he := operator_average (show p ∈ freeUltrafilters Z from hp) hk f
  rw [average_zero f h,map_zero] at he
  erw [he,inner_zero_right] at hlim
  exact hlim

variable [Nonempty I]

theorem powers_free {q : Ultrafilter ℕ} (hq : (q : Filter ℕ) ≤ atTop) :
    q.map (powers r) ∈ freeUltrafilters Z := by
  change (q.map (powers r) : Filter Z) ≤ Filter.cofinite
  rw [Ultrafilter.coe_map]
  exact (escapes (r := r) (f := fun n ↦ order r ^ n) (fun _ ↦ le_rfl)).mono_left hq

theorem powers_wot (v f : L2 r) :
    Tendsto (fun n ↦ inner ℂ v ((system r).koopmanRep (powers r n) f)) atTop
      (𝓝 (inner ℂ v (average f))) := by
  rw [tendsto_iff_ultrafilter]
  intro q hq
  have ht := tendsto_ultrafilterOperator_coeff (system r).koopmanRep (q.map (powers r)) v f
  rw [Ultrafilter.coe_map,Filter.tendsto_map'_iff,
    operator_average (powers_free hq) (powers_match hq) f,shift_zero] at ht
  exact ht

theorem base_rigid (u v : Lp ℂ 2 (law r)) :
    Tendsto (fun n ↦ inner ℂ u ((odometer r).koopmanRep (powers r n) v)) atTop
      (𝓝 (inner ℂ u v)) := by
  have ht := powers_wot (lift u) (lift v)
  rw [average_base] at ht
  have hh (n) : (system r).koopmanRep (powers r n) (lift v) =
      lift ((odometer r).koopmanRep (powers r n) v) :=
    ((projection r).pullback_koopman _ v).symm
  have he (g : Lp ℂ 2 (law r)) : inner ℂ (lift u) (lift g) = inner ℂ u g :=
    (projection r).pullback.inner_map_map u g
  rw [he] at ht
  refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [hh]
  exact he _

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.RankFieldConstruction -/

/-! # The finite-field construction in Section 4 -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits

/-- Iterating the single-step cocycle gives the cocycle of addition by n.
The identity holds on the exceptional orbit by the zero convention.
The adjacent-digit formula off that orbit is proved in `series`. -/
theorem cocycle_sum {r : Alphabet} (x : K r) (n : ℕ) :
    jump n x = ∑ i ∈ Finset.range n, jump 1 (embed r i + x) := by
  induction n with
  | zero => simp [jump_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,Nat.cast_succ,add_comm _ (1:ℤ),jump_add,add_comm]

namespace Joint

variable {I : Type} [Fintype I]


variable {r : I → Alphabet} [Nonempty I]

theorem base_strong (v : Lp ℂ 2 (odometer r).measure) :
    Tendsto (fun n ↦ (odometer r).koopmanRep (powers r n) v) atTop (𝓝 v) := by
  rw [tendsto_iff_ultrafilter]
  intro q hq
  have he : ultrafilterOperator (odometer r).koopmanRep (q.map (powers r)) v = v := by
    apply ext_inner_left ℂ
    intro u
    apply tendsto_nhds_unique
      (tendsto_ultrafilterOperator_coeff (odometer r).koopmanRep (q.map (powers r)) u v)
    rw [Ultrafilter.coe_map,Filter.tendsto_map'_iff]
    exact (base_rigid u v).mono_left hq
  have ht := tendsto_orbit_of_ultrafilter_fixed _ _ _ he
  rw [Ultrafilter.coe_map,Filter.tendsto_map'_iff] at ht
  exact ht

/-- Combining the explicit powers, conditional expectation, relative
mixing and the support calculation for the independent product. -/
theorem construction (h : Independent r) :
    (system r).IsErgodic ∧ (odometer r).IsErgodic ∧
    (∀ v : Lp ℂ 2 (odometer r).measure,
      Tendsto (fun n ↦ (odometer r).koopmanRep (powers r n) v) atTop (𝓝 v)) ∧
    (∀ f : L2 r, ⇑(average f) =ᵐ[mass r] MeasureTheory.condExp (baseSigma r) (mass r) ⇑f) ∧
    (∀ v f : L2 r, Tendsto (fun n ↦ inner ℂ v ((system r).koopmanRep (powers r n) f)) atTop
      (𝓝 (inner ℂ v (average f)))) ∧
    (∀ f : L2 r, (∀ g : Lp ℂ 2 (law r), inner ℂ (lift g) f = 0) →
      ∀ v : L2 r, Tendsto (fun a ↦ inner ℂ v ((system r).koopmanRep a f))
        Filter.cofinite (𝓝 0)) ∧
    (∀ A : Set (Space r), MeasurableSet A →
      (MeasurableSet[(system r).supportSigma (freeUltrafilters Z)] A ↔
        ∃ B : Set (K r), MeasurableSet B ∧ A =ᵐ[mass r] Prod.fst ⁻¹' B)) ∧
    SharpDegree (order r) :=
  ⟨ergodic h,base_ergodic h,base_strong,average_condExp,powers_wot,mixing_added,
    fun _ hA ↦ support_iff hA,sharp h⟩

end Joint
end LightMixing.FieldDigits
end
end
