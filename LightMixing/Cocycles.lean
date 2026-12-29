module

public import LightMixing.BernoulliProducts
public import LightMixing.Covers
public import LightMixing.ReplacementJoining
public import LightMixing.SignConjugates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

@[expose] public section

/-! ## LightMixing.OddLift -/

/-! # The odd subspace of a uniform two-sheet extension -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical
namespace LightMixing.SignCocycle
variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
  (c : SignCocycle T)

def binary : BinaryData c.system T where
  base := c.projection
  proj := rfl
  flip := by
    let f : X × Bool → X × Bool := fun z ↦ (z.1,!z.2)
    have hm : Measurable f :=
      measurable_fst.prodMk ((measurable_of_countable (fun v : Bool ↦ !v)).comp measurable_snd)
    refine ⟨f,⟨hm,?_⟩,?_⟩
    · change (sheetMeasure T.measure).map f = sheetMeasure T.measure
      ext A hA
      rw [Measure.map_apply hm hA,sheetMeasure_apply (hm hA),sheetMeasure_apply hA,add_comm]
      rfl
    · intro g
      funext x
      change f (c.act g x) = c.act g (f x)
      by_cases h : c.val g x.1 = 1 <;> simp [act,f,h]
  swap := rfl

def parity (z : X × Bool) : ℝ := if z.2 then -1 else 1

theorem parity_measurable : Measurable (parity (X := X)) :=
  measurable_const.ite (measurable_snd (measurableSet_singleton true)) measurable_const

omit [MeasurableSpace X] in
theorem parity_abs (z : X × Bool) : |parity z| = 1 := by
  rcases z with ⟨_,_|_⟩ <;> simp [parity]

theorem parity_act (g : G) (z : X × Bool) : parity (c.act g z) = parity z * c.val g z.1 := by
  rcases z with ⟨x,b⟩
  rcases sign_alternative (c.abs_eq g x) with h|h <;> cases b <;> norm_num [parity,act,h]

def modulate : Lp ℂ 2 c.system.measure →L[ℂ] Lp ℂ 2 c.system.measure :=
  realMultiplier _ parity parity_measurable (fun x ↦ (parity_abs x).le)

theorem modulate_apply (v : Lp ℂ 2 c.system.measure) :
    ⇑(c.modulate v) =ᵐ[c.system.measure] fun z ↦ (parity z : ℂ) * v z :=
  realMultiplier_apply _

def oddLift : Lp ℂ 2 T.measure →L[ℂ] Lp ℂ 2 c.system.measure :=
  c.modulate.comp c.projection.pullback.toContinuousLinearMap

theorem oddLift_apply (f : Lp ℂ 2 T.measure) :
    ⇑(c.oddLift f) =ᵐ[c.system.measure] fun z ↦ (parity z : ℂ) * f z.1 := by
  refine (c.modulate_apply (c.projection.pullback f)).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f c.projection.preserves] with z hz
  exact congrArg (fun w ↦ (parity z : ℂ) * w) hz

theorem oddLift_range (v : Lp ℂ 2 c.system.measure) (h : c.binary.flip.pullback v = -v) :
    ∃ f, c.oddLift f = v := by
  let a : X → ℂ := fun x ↦ v (x,false)
  have ha : Measurable a := (Lp.stronglyMeasurable v).measurable.comp measurable_prodMk_right
  have ht : (fun z ↦ v (z.1,!z.2)) =ᵐ[c.system.measure] fun z ↦ -v z := by
    have hh : (c.binary.flip.pullback v : X × Bool → ℂ) =ᵐ[c.system.measure]
        v ∘ c.binary.flip.toFun := Lp.coeFn_compMeasurePreserving _ c.binary.flip.preserves
    rw [h] at hh
    exact hh.symm.trans (Lp.coeFn_neg _)
  have he : ⇑(c.modulate v) =ᵐ[c.system.measure] a ∘ c.projection.toFun := by
    filter_upwards [ht,c.modulate_apply v] with z hz hv
    rw [hv]
    change (parity z : ℂ) * v z = v (z.1,false)
    rcases z with ⟨x,_|_⟩ <;> simp [parity] at hz ⊢
    exact hz.symm
  have hm : MemLp a 2 T.measure := by
    rw [← c.projection.preserves.map_eq,memLp_map_measure_iff ha.aestronglyMeasurable
      c.projection.preserves.measurable.aemeasurable]
    exact (Lp.memLp _).ae_eq he
  have he' : c.projection.pullback (hm.toLp a) = c.modulate v := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ c.projection.preserves).trans
      ((c.projection.preserves.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp).trans he.symm)
  refine ⟨hm.toLp a,?_⟩
  change c.modulate (c.projection.pullback _) = _
  rw [he']
  apply Lp.ext
  filter_upwards [c.modulate_apply (c.modulate v), c.modulate_apply v] with z h₁ h₂
  rw [h₁,h₂,← mul_assoc,← Complex.ofReal_mul,sign_square (parity_abs z),Complex.ofReal_one,one_mul]

end LightMixing.SignCocycle
end
end

/-! ## LightMixing.SignBlock -/

/-! # Products on a finite orbit segment -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical symmDiff
namespace LightMixing.Signs
variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
  (T : Mixing.System G X)

def block (F : Finset G) (v : X → ℝ) (x : X) := ∏ g ∈ F, v (T.act g x)

theorem block_measurable (F : Finset G) {v : X → ℝ} (hm : Measurable v) :
    Measurable (block T F v) :=
  F.measurable_prod fun g _ ↦ hm.comp (T.preserves g).measurable

theorem block_bound (F : Finset G) {v : X → ℝ} (hu : ∀ x, |v x| ≤ 1) (x : X) :
    |block T F v x| ≤ 1 := by
  induction F using Finset.induction_on with
  | empty => simp [block]
  | @insert g F hg ih =>
    change |∏ k ∈ insert g F, v (T.act k x)| ≤ 1
    rw [Finset.prod_insert hg,abs_mul]
    exact (mul_le_mul (hu _) ih (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem block_unit (F : Finset G) {v : X → ℝ} (hu : ∀ x, |v x| = 1) (x : X) :
    |block T F v x| = 1 := by
  unfold block
  simp only [Finset.abs_prod,hu,Finset.prod_const_one]

theorem block_finite (F : Finset G) {v : X → ℝ} (hf : (range v).Finite) :
    (range (block T F v)).Finite := by
  induction F using Finset.induction_on with
  | empty =>
    apply (finite_singleton (1:ℝ)).subset
    rintro _ ⟨x,rfl⟩
    simp [block]
  | @insert g F hg ih =>
    apply (hf.image2 (· * ·) ih).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨T.act g x,rfl⟩,_,⟨x,rfl⟩,by simp [block,hg]⟩

theorem block_update (F : Finset G) {D : Set X} {v s : X → ℝ} {b : ℝ}
    (hb : ∀ x ∈ D, v x = b)
    (hsep : ∀ x, ∀ g ∈ F, ∀ h ∈ F, T.act g x ∈ D → T.act h x ∈ D → g = h)
    (x : X) :
    block T F (D.piecewise s v) x - block T F v x =
      ∑ g ∈ F, (T.act g ⁻¹' D).indicator (block T (F.erase g) v) x * (s (T.act g x) - b) := by
  by_cases h : ∃ g ∈ F, T.act g x ∈ D
  · obtain ⟨g,hg,hx⟩ := h
    have hh (k : G) (hk : k ∈ F) (hne : k ≠ g) : T.act k x ∉ D :=
      fun h' ↦ hne (hsep _ _ hk _ hg h' hx)
    rw [Finset.sum_eq_single_of_mem g hg (fun k hk hne ↦ by simp [hh k hk hne]),
      indicator_of_mem (show x ∈ T.act g ⁻¹' D from hx)]
    have he : block T (F.erase g) (D.piecewise s v) x = block T (F.erase g) v x := by
      apply Finset.prod_congr rfl
      intro k hk
      obtain ⟨hne,hk'⟩ := Finset.mem_erase.mp hk
      simp [hh k hk' hne]
    change (∏ k ∈ F, D.piecewise s v (T.act k x)) - (∏ k ∈ F, v (T.act k x)) = _
    rw [← Finset.prod_erase_mul _ _ hg,← Finset.prod_erase_mul F (fun k ↦ v (T.act k x)) hg,
      show D.piecewise s v (T.act g x) = s (T.act g x) by simp [hx],hb _ hx, mul_sub]
    unfold block at he ⊢
    rw [he]
  · push Not at h
    have he : block T F (D.piecewise s v) x = block T F v x :=
      Finset.prod_congr rfl fun k hk ↦ by simp [h k hk]
    rw [he,sub_self]
    exact (Finset.sum_eq_zero fun k hk ↦ by simp [h k hk]).symm

end LightMixing.Signs
end
end

/-! ## LightMixing.SignWindow -/

/-! # Simultaneously controlling the near and far translates of a product of signs -/

section
noncomputable section
open Filter Finset
open scoped Topology Classical symmDiff
namespace LightMixing.Signs
variable {G : Type*} [CommGroup G]

def edge (F : Finset G) (g : G) := F ∆ F.image (fun x ↦ x * g)
def short (F : Finset G) := (F ×ˢ F).image (fun xy ↦ xy.1⁻¹ * xy.2)

theorem edge_large {F : Finset G} {g : G} (hg : g ∉ short F) :
    F.card ≤ (edge F g).card := by
  apply Finset.card_le_card
  intro x hx
  rw [edge,Finset.symmDiff_def]
  apply mem_union_left
  refine mem_sdiff.mpr ⟨hx,?_⟩
  intro h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact hg (mem_image.mpr ⟨(y,y*g),mem_product.mpr ⟨hy,hx⟩,inv_mul_cancel_left _ _⟩)

structure Window (E : Finset G) (n : ℕ) where
  F : Finset G
  b : ℝ
  hb : b ∈ Set.Icc (0:ℝ) 1
  small : ∀ g ∈ E, 1 - b ^ (edge F g).card ≤ stageError n
  large : ∀ g ∉ short F, b ^ (edge F g).card ≤ stageError n

theorem exists_window (E : Finset G) (n : ℕ) : Nonempty (Window E n) := by
  let r := stageError n
  have hr : 0 < r := stageError_pos n
  have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have ht : Tendsto (fun x : ℝ ↦ 1 - r ^ x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ 1 - r ^ x) 0 :=
      continuousAt_const.sub (continuousAt_const.rpow continuousAt_id (Or.inl hr.ne'))
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ioi 0)
  obtain ⟨δ,hδ,hb⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and (ht.eventually_lt_const hr)).exists
  obtain ⟨F,hF,h⟩ := abelian_folner_window E (show 0 < δ from hδ)
  have hpos : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr hF
  let b := r ^ (1 / (F.card:ℝ))
  have hp : 0 ≤ b := (Real.rpow_pos_of_pos hr _).le
  have h1 : b ≤ 1 := Real.rpow_le_one hr.le hr1 (by positivity)
  have he (k : ℕ) : b ^ k = r ^ ((k:ℝ) / (F.card:ℝ)) := by
    unfold b
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    ring
  refine ⟨⟨F,b,⟨hp,h1⟩,?_,?_⟩⟩
  · intro g hg
    rw [he]
    exact (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_ge hr hr1
      ((div_le_iff₀ hpos).mpr (h g hg))) 1).trans hb.le
  · intro g hg
    refine (pow_le_pow_of_le_one hp h1 (edge_large hg)).trans ?_
    rw [he,div_self hpos.ne',Real.rpow_one]

end LightMixing.Signs
end
end

/-! ## LightMixing.SignEdge -/

/-! # Correlations of products of orbit signs -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical symmDiff
namespace LightMixing.Signs
variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
  {T : Mixing.System G X}

omit [CommGroup G] in
theorem prod_edges (F H : Finset G) (a : G → ℝ) (ha : ∀ g, |a g| = 1) :
    (∏ g ∈ F, a g) * (∏ g ∈ H, a g) = ∏ g ∈ F ∆ H, a g := by
  have he : F \ (F ∩ H) = F \ H := by ext; simp
  have he' : H \ (F ∩ H) = H \ F := by ext; simp
  have hd : Disjoint (F \ H) (H \ F) := by
    rw [Finset.disjoint_left]
    intro g hg hh
    exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_sdiff.mp hh).1
  rw [← Finset.prod_sdiff (f := a) (Finset.inter_subset_left (s₁ := F) (s₂ := H)),
    ← Finset.prod_sdiff (f := a) (Finset.inter_subset_right (s₁ := F) (s₂ := H)),
    he,he',Finset.symmDiff_def,Finset.prod_union hd,mul_mul_mul_comm,← Finset.prod_mul_distrib]
  have h (i) := sign_square (ha i)
  simp [h]

theorem boundary_block (F : Finset G) {v : X → ℝ} (hu : ∀ x, |v x| = 1) (g : G) :
    signBoundary T (block T F v) g = block T (edge F g) v := by
  funext x
  let a (k : G) := v (T.act k x)
  have he : block T F v (T.act g x) = ∏ k ∈ F.image (fun h ↦ h*g), a k := by
    rw [Finset.prod_image (mul_left_injective g).injOn]
    simp [a,block,T.act_mul]
  rw [signBoundary,he]
  exact prod_edges F _ a (fun _ ↦ hu _)

theorem multiply_test {u v : X → ℝ} (hm : Measurable u) (hu : ∀ x, |u x| = 1)
    (hv : Measurable v) (hw : ∀ x, |v x| = 1) (g : G) {C : Set X} (hc : MeasurableSet C)
    {r : ℝ}
    (hp : (∫ x in C ∩ {x | signBoundary T u g x = 1}, signBoundary T v g x ∂T.measure) =
      r * T.measure.real (C ∩ {x | signBoundary T u g x = 1}))
    (hn : (∫ x in C \ {x | signBoundary T u g x = 1}, signBoundary T v g x ∂T.measure) =
      r * T.measure.real (C \ {x | signBoundary T u g x = 1})) :
    (∫ x in C, signBoundary T (u*v) g x ∂T.measure) =
      r * ∫ x in C, signBoundary T u g x ∂T.measure := by
  let D := {x | signBoundary T u g x = 1}
  have hd : MeasurableSet D := (signBoundary_measurable hm g) (measurableSet_singleton _)
  have h₁ : Integrable (signBoundary T (u*v) g) T.measure :=
    signBoundary_integrable (hm.mul hv) (fun x ↦ by simp [abs_mul,hu,hw]) g
  have h₂ := signBoundary_integrable (T := T) hm hu g
  have he (x) : signBoundary T (u*v) g x = signBoundary T u g x * signBoundary T v g x := by
    simp [signBoundary,mul_mul_mul_comm]
  have hs : signBoundary T u g =ᵐ[T.measure.restrict (C ∩ D)] (fun _ ↦ (1:ℝ)) := by
    filter_upwards [ae_restrict_mem (hc.inter hd)] with x hx using hx.2
  have ht : signBoundary T u g =ᵐ[T.measure.restrict (C \ D)] (fun _ ↦ (-1:ℝ)) := by
    filter_upwards [ae_restrict_mem (hc.diff hd)] with x hx using
      (sign_alternative (signBoundary_abs (T := T) hu g x)).resolve_left hx.2
  have hpos : signBoundary T (u*v) g =ᵐ[T.measure.restrict (C ∩ D)] signBoundary T v g := by
    filter_upwards [hs] with x hx using (he x).trans (by rw [hx,one_mul])
  have hneg : signBoundary T (u*v) g =ᵐ[T.measure.restrict (C \ D)] fun x ↦ -signBoundary T v g x := by
    filter_upwards [ht] with x hx using (he x).trans (by rw [hx,neg_one_mul])
  change (∫ x in C ∩ D, signBoundary T v g x ∂T.measure) = r * T.measure.real (C ∩ D) at hp
  change (∫ x in C \ D, signBoundary T v g x ∂T.measure) = r * T.measure.real (C \ D) at hn
  have hdis : Disjoint (C ∩ D) (C \ D) := disjoint_left.mpr (fun _ h k ↦ k.2 h.2)
  rw [← inter_union_sdiff C D, setIntegral_union hdis
    (hc.diff hd) h₁.integrableOn h₁.integrableOn, setIntegral_union hdis
    (hc.diff hd) h₂.integrableOn h₂.integrableOn, integral_congr_ae hpos,integral_congr_ae hneg,
    integral_congr_ae hs,integral_congr_ae ht,integral_neg,hp,hn,setIntegral_const,setIntegral_const]
  simp only [smul_eq_mul,D]
  ring

end LightMixing.Signs
end
end

/-! ## LightMixing.SignColours -/

/-! # A countable partition which separates translates on a finite window -/

section
noncomputable section
open MeasureTheory MeasurableSpace Filter Set Mixing
open scoped Classical
namespace LightMixing.Signs
variable {G X : Type*} [CommGroup G] [MeasurableSpace X] [CountablySeparated X]
    {T : Mixing.System G X}

theorem colours (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (F : Finset G) :
    ∃ D : ℕ → Set X, (∀ n, MeasurableSet (D n)) ∧
      Pairwise (Function.onFun _root_.Disjoint D) ∧
      (∀ᵐ x ∂T.measure, ∃ n, x ∈ D n) ∧
      ∀ n x, ∀ g ∈ F, ∀ h ∈ F, T.act g x ∈ D n → T.act h x ∈ D n → g = h := by
  obtain ⟨f,hf,hi⟩ := measurable_injection_nat_bool_of_countablySeparated X
  let W := Σ n : ℕ, Fin n → Bool
  let _ : Nonempty W := ⟨⟨0,fun _ ↦ true⟩⟩
  obtain ⟨a,ha⟩ := exists_surjective_nat W
  let C (w : W) := {x | ∀ i : Fin w.1, f x i.val = w.2 i}
  have hc (w : W) : MeasurableSet (C w) := by
    simp only [C,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      ((measurable_pi_apply _).comp hf) measurable_const
  let L := ((F ×ˢ F).image fun gh ↦ gh.1 * gh.2⁻¹).erase 1
  let B (n : ℕ) := C (a n) \ ⋃ g : L, T.act g ⁻¹' C (a n)
  have hb (n : ℕ) : MeasurableSet (B n) := (hc _).diff
    (MeasurableSet.iUnion fun g ↦ (T.preserves g).measurable (hc _))
  refine ⟨disjointed B,MeasurableSet.disjointed hb,disjoint_disjointed _,?_,?_⟩
  · filter_upwards [hfree] with x hx
    have hne (g : L) : ∀ᶠ n in atTop, ∃ i : Fin n, f (T.act g x) i.val ≠ f x i.val := by
      have h : f (T.act g x) ≠ f x := fun he ↦ hx g (Finset.mem_erase.mp g.property).1 (hi he)
      obtain ⟨k,hk⟩ := Function.ne_iff.mp h
      filter_upwards [eventually_gt_atTop k] with n hn
      exact ⟨⟨k,hn⟩,hk⟩
    obtain ⟨m,hm⟩ := (eventually_all.mpr hne).exists
    obtain ⟨n,hn⟩ := ha ⟨m,fun i ↦ f x i.val⟩
    rw [← mem_iUnion,iUnion_disjointed]
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    unfold B
    rw [hn]
    refine ⟨fun _ ↦ rfl,?_⟩
    intro hy
    obtain ⟨g,hg⟩ := mem_iUnion.mp hy
    obtain ⟨i,hi'⟩ := hm g
    exact hi' (hg i)
  · intro n x g hg h hh h₁ h₂
    by_contra hne
    have hm : g * h⁻¹ ∈ L :=
      Finset.mem_erase.mpr ⟨mt mul_inv_eq_one.mp hne,
        Finset.mem_image.mpr ⟨(g,h),Finset.mem_product.mpr ⟨hg,hh⟩,rfl⟩⟩
    apply (disjointed_le B n h₂).2
    refine mem_iUnion.mpr ⟨⟨_,hm⟩,?_⟩
    change (T.act (g * h⁻¹) ∘ T.act h) x ∈ C _
    rw [← T.act_mul,inv_mul_cancel_right]
    exact (disjointed_le B n h₁).1

end LightMixing.Signs
end
end

/-! ## LightMixing.SignSplit -/

/-! # Splitting finite test families on a free probability space -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical ENNReal
namespace LightMixing.Signs
variable {G X : Type*} [CommGroup G] [MeasurableSpace X] [StandardBorelSpace X]
    {T : Mixing.System G X}

theorem point_mass_zero [Infinite G]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x) (x : X) :
    T.measure {x} = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! h
  obtain ⟨m,c,_,_,_,_,hc,_⟩ := fine_orbit_coloring hfree ∅ (by norm_num : (0:ℝ) < 1)
    (half_pos h)
  have hs : ({x} : Set X) ⊆ c ⁻¹' {c x} := singleton_subset_iff.mpr rfl
  exact (not_le.mpr (half_lt_self h)) ((measureReal_mono hs).trans (hc _))

variable {μ : Measure X} [IsProbabilityMeasure μ] (hμ : ∀ x : X, μ {x} = 0)
include hμ

theorem split_set {C : Set X} (hC : MeasurableSet C) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ A ⊆ C, MeasurableSet A ∧ μ.real A = p * μ.real C := by
  let f := Real.arctan ∘ embeddingReal X
  have hf : Measurable f := Real.continuous_arctan.measurable.comp (measurable_embeddingReal X)
  have hi : Function.Injective f :=
    Real.arctan_injective.comp (measurableEmbedding_embeddingReal X).injective
  let D := fun t ↦ C ∩ {x | f x < t}
  have hD (t : ℝ) : MeasurableSet (D t) := hC.inter (measurableSet_lt hf measurable_const)
  have cont : Continuous (fun t ↦ μ.real (D t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hz : μ {x | f x = t} = 0 := by
      by_cases h : ∃ y, f y = t
      · obtain ⟨y,hy⟩ := h
        exact measure_mono_null (fun x hx ↦ hi ((show f x = t from hx).trans hy.symm)) (hμ y)
      · rw [show {x | f x = t} = ∅ by ext; simp [not_exists.mp h],measure_empty]
    have hn : ∀ᵐ x ∂μ, f x ≠ t := by
      rw [ae_iff]
      simpa only [not_not] using hz
    have h : ContinuousAt (fun u ↦ ∫ x, (D u).indicator (1 : X → ℝ) x ∂μ) t := by
      refine continuousAt_of_dominated (bound := fun _ ↦ (1:ℝ)) ?_ ?_ (integrable_const _) ?_
      · exact Eventually.of_forall fun u ↦ (measurable_const.indicator (hD u)).aestronglyMeasurable
      · exact Eventually.of_forall fun u ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ D u <;> simp [hx]
      · filter_upwards [hn] with x hx
        apply tendsto_const_nhds.congr'
        rcases hx.lt_or_gt with h|h
        · filter_upwards [lt_mem_nhds h] with u hu
          simp [D,Set.indicator,h,show f x < u from hu]
        · filter_upwards [gt_mem_nhds h] with u hu
          simp [D,Set.indicator,h.not_gt,(show u < f x from hu).not_gt]
    simpa only [integral_indicator_one (hD _)] using h
  have h0 : D (-(Real.pi/2)) = ∅ := by
    ext x
    simp [D,f,(Real.neg_pi_div_two_lt_arctan _).not_gt]
  have h1 : D (Real.pi/2) = C := by
    ext x
    simp [D,f,Real.arctan_lt_pi_div_two]
  have h : p * μ.real C ∈ Icc (μ.real (D (-(Real.pi/2)))) (μ.real (D (Real.pi/2))) := by
    rw [h0,h1,measureReal_empty]
    exact ⟨mul_nonneg hp.1 measureReal_nonneg,mul_le_of_le_one_left measureReal_nonneg hp.2⟩
  obtain ⟨t,ht⟩ := intermediate_value_univ _ _ cont h
  exact ⟨D t,inter_subset_left,hD t,ht⟩

end LightMixing.Signs
end
end

/-! ## LightMixing.SignTests -/

/-! # A sign with a prescribed average against a finite family of simple functions -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Classical
namespace LightMixing.Signs

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem sum_fibres [Fintype ι] (D : ι → Set X) (hd : ∀ i, MeasurableSet (D i))
    (hu : ∀ x, ∃! i, x ∈ D i) {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∑ i, ∫ x in D i, f x ∂μ := by
  simp_rw [← integral_indicator (hd _)]
  rw [← integral_finsetSum _ fun i _ ↦ hf.indicator (hd i)]
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨i,hi,h⟩ := hu x
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · exact fun j _ hj ↦ indicator_of_notMem (mt (h j) hj) _
  · simp

variable [StandardBorelSpace X]

theorem split_tests [Finite ι] (hμ : ∀ x : X, μ {x} = 0) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (f : ι → X → ℝ) (hm : ∀ i, Measurable (f i))
    (hfin : ∀ i, (range (f i)).Finite) (hi : ∀ i, Integrable (f i) μ) :
    ∃ s : X → ℝ, Measurable s ∧ (∀ x, |s x| = 1) ∧
      ∀ i, (∫ x, f i x * s x ∂μ) = b * ∫ x, f i x ∂μ := by
  let _ := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (range (f i)) := fun i ↦ (hfin i).fintype
  let J := ∀ i, range (f i)
  let r (x : X) : J := fun i ↦ ⟨f i x, x,rfl⟩
  let D := fun j : J ↦ {x | r x = j}
  have hd (j : J) : MeasurableSet (D j) := by
    rw [show D j = ⋂ i, {x | f i x = (j i).val} by
        ext x
        simp only [mem_iInter,mem_ofPred_eq,D]
        exact ⟨fun h i ↦ congrArg Subtype.val (congrFun h i),fun h ↦ funext fun i ↦ Subtype.ext (h i)⟩]
    exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (hm i) measurable_const
  have hu : ∀ x, ∃! j, x ∈ D j := fun x ↦ ⟨r x,rfl,fun _ h ↦ Eq.symm h⟩
  have hp : (1+b)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  choose A ha hA hval using fun j ↦ split_set hμ (hd j) hp
  let B := ⋃ j, A j
  have hB : MeasurableSet B := MeasurableSet.iUnion hA
  let s (x : X) := (2:ℝ) * B.indicator 1 x - 1
  have hs : Measurable s := (measurable_const.mul (measurable_const.indicator hB)).sub
    measurable_const
  have hs' (x : X) : |s x| = 1 := by by_cases h : x ∈ B <;> norm_num [s,h]
  have hsint : Integrable s μ := bounded_sign_integrable hs (fun x ↦ (hs' x).le)
  have hav (j : J) : (∫ x in D j, s x ∂μ) = b * μ.real (D j) := by
    have he : D j ∩ B = A j := by
      ext x
      constructor
      · rintro ⟨h₁,h₂⟩
        obtain ⟨k,hk⟩ := mem_iUnion.mp h₂
        have hkj : k = j := (show r x = k from ha k hk).symm.trans h₁
        exact hkj ▸ hk
      · exact fun h ↦ ⟨ha j h,mem_iUnion.mpr ⟨j,h⟩⟩
    unfold s
    rw [integral_sub (((integrable_const _).indicator hB).const_mul _) (integrable_const _),
      integral_const_mul,setIntegral_indicator hB,he,setIntegral_const]
    simp only [Pi.one_apply]
    rw [setIntegral_const,hval]
    simp only [smul_eq_mul]
    ring
  refine ⟨s,hs,hs',?_⟩
  intro i
  have hfi : Integrable (fun x ↦ f i x * s x) μ := by
    apply (hi i).mono ((hm i).mul hs).aestronglyMeasurable
    filter_upwards with x
    simp [Real.norm_eq_abs,hs']
  rw [sum_fibres D hd hu hfi,sum_fibres D hd hu (hi i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : f i =ᵐ[μ.restrict (D j)] fun _ ↦ (j i).val := by
    filter_upwards [ae_restrict_mem (hd j)] with x hx
    exact congrArg (fun k : J ↦ (k i).val) (show r x = j from hx)
  change (∫ x in D j, (f i * s) x ∂μ) = _
  rw [integral_congr_ae (he.mul (EventuallyEq.rfl (f := s))),integral_congr_ae he]
  change (∫ x in D j, (j i).val * s x ∂μ) = _
  rw [integral_const_mul,hav,setIntegral_const,smul_eq_mul]
  ring

end LightMixing.Signs
end
end

/-! ## LightMixing.SignUpdate -/

/-! # Updating one colour while preserving finitely many orbit moments -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Classical
namespace LightMixing.Signs
variable {G X J : Type*} [CommGroup G] [MeasurableSpace X]
  {T : Mixing.System G X}

omit [MeasurableSpace X] in
theorem piece_bound {D : Set X} {v : X → ℝ} (h : ∀ x, |v x| ≤ 1) (x : X) :
    |D.indicator v x| ≤ 1 := by
  by_cases hx : x ∈ D <;> simp [hx,h]

theorem split_shift [StandardBorelSpace X] [Finite J] (hμ : ∀ x : X, T.measure {x} = 0)
    {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (g : J → G) (f : J → X → ℝ)
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i, (range (f i)).Finite)
    (hu : ∀ i x, |f i x| ≤ 1) :
    ∃ s : X → ℝ, Measurable s ∧ (∀ x, |s x| = 1) ∧
      ∀ i, (∫ x, f i x * (s (T.act (g i) x) - b) ∂T.measure) = 0 := by
  let a (i : J) := f i ∘ T.act (g i)⁻¹
  have ha (i) : Measurable (a i) := (hm i).comp (T.preserves _).measurable
  have hu' (i x) : |a i x| ≤ 1 := hu _ _
  have hi (i) := bounded_sign_integrable (μ := T.measure) (ha i) (hu' i)
  obtain ⟨s,hs,hs',h⟩ := split_tests hμ hb a ha
    (fun i ↦ (hf i).subset (range_comp_subset_range _ _)) hi
  refine ⟨s,hs,hs',?_⟩
  intro i
  have he : (fun x ↦ f i x * (s (T.act (g i) x) - b)) =
      (fun x ↦ a i x * (s x - b)) ∘ T.act (g i) := by
    funext x
    have hh : T.act (g i)⁻¹ (T.act (g i) x) = x := by
      change (T.act (g i)⁻¹ ∘ T.act (g i)) x = x
      rw [← T.act_mul,inv_mul_cancel,T.act_one]; rfl
    simp [a,hh]
  have hint : Integrable (fun x ↦ a i x * s x) T.measure :=
    bounded_sign_integrable ((ha i).mul hs) (fun x ↦ by simpa [abs_mul,hs'] using hu' i x)
  rw [he]
  have meas : Measurable (fun x ↦ a i x * (s x - b)) := (ha i).mul (hs.sub measurable_const)
  refine (integral_map (T.preserves (g i)).aemeasurable meas.aestronglyMeasurable).symm.trans ?_
  rw [(T.preserves _).map_eq]
  simp_rw [mul_sub]
  rw [integral_sub hint ((hi i).mul_const _),h,integral_mul_const,mul_comm,sub_self]


variable [StandardBorelSpace X] [Finite J] (hμ : ∀ x : X, T.measure {x} = 0)
  {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (F : J → Finset G) (C : J → Set X)
  (hc : ∀ i, MeasurableSet (C i))
include hμ hb hc

theorem update_colour {D : Set X} (hd : MeasurableSet D)
    (hsep : ∀ i x, ∀ g ∈ F i, ∀ h ∈ F i, T.act g x ∈ D → T.act h x ∈ D → g = h)
    {v : X → ℝ} (hv : Measurable v) (hfin : (range v).Finite)
    (hu : ∀ x, |v x| ≤ 1) (hvD : ∀ x ∈ D, v x = b) :
    ∃ s : X → ℝ, Measurable s ∧ (∀ x, |s x| = 1) ∧
      ∀ i, (∫ x in C i, block T (F i) (D.piecewise s v) x ∂T.measure) =
        ∫ x in C i, block T (F i) v x ∂T.measure := by
  let I := Σ i : J, ↥(F i)
  let g (a : I) : G := a.2.val
  let A (a : I) := C a.1 ∩ T.act (g a) ⁻¹' D
  let f (a : I) := (A a).indicator (block T ((F a.1).erase (g a)) v)
  have hm (a) : Measurable (f a) := (block_measurable T _ hv).indicator
    ((hc _).inter ((T.preserves _).measurable hd))
  have hf (a) : (range (f a)).Finite := by
    apply ((block_finite T ((F a.1).erase (g a)) hfin).insert 0).subset
    rintro _ ⟨x,rfl⟩
    by_cases h : x ∈ A a
    · exact Or.inr ⟨x,(indicator_of_mem h _).symm⟩
    · exact Or.inl (indicator_of_notMem h _)
  have hu' (a x) : |f a x| ≤ 1 := piece_bound (block_bound T _ hu) x
  obtain ⟨s,hs,habs,h⟩ := split_shift hμ hb g f hm hf hu'
  refine ⟨s,hs,habs,?_⟩
  intro i
  let u := D.piecewise s v
  have hum : Measurable u := hs.piecewise hd hv
  have huu (x : X) : |u x| ≤ 1 := by by_cases hx : x ∈ D <;> simp [u,hx,habs,hu]
  let r (a : I) (x : X) := f a x * (s (T.act (g a) x) - b)
  have hr (a) : Integrable (r a) T.measure := by
    have hm' := (hm a).mul ((hs.comp (T.preserves (g a)).measurable).sub
      (measurable_const (a := b)))
    apply (integrable_const (2:ℝ)).mono' hm'.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,Pi.sub_apply,Function.comp_apply]
    refine (mul_le_mul (hu' a x) (abs_sub _ _) (abs_nonneg _) zero_le_one).trans ?_
    rw [habs,abs_of_nonneg hb.1]
    linarith [hb.2]
  have he : (C i).indicator (fun x ↦ block T (F i) u x - block T (F i) v x) =
      fun x ↦ ∑ k : F i, r ⟨i,k⟩ x := by
    funext x
    by_cases hx : x ∈ C i
    · rw [indicator_of_mem hx,block_update T _ hvD (hsep i),← Finset.sum_attach]
      simp [r,f,g,A,hx,Set.indicator]
    · simp [r,f,g,A,hx,Set.indicator]
  apply sub_eq_zero.mp
  rw [← integral_sub (bounded_sign_integrable (μ := T.measure) (block_measurable T _ hum)
      (block_bound T _ huu)).integrableOn (bounded_sign_integrable (μ := T.measure)
      (block_measurable T _ hv) (block_bound T _ hu)).integrableOn,← integral_indicator (hc i),
    he,integral_finsetSum _ (fun k _ ↦ hr ⟨i,k⟩)]
  exact Finset.sum_eq_zero fun k _ ↦ h ⟨i,k⟩

end LightMixing.Signs
end
end

/-! ## LightMixing.SignRealize -/

/-! # Independent sign moments in finite windows of an essentially free action -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Classical
namespace LightMixing.Signs
variable {G X J : Type*} [CommGroup G] [MeasurableSpace X]
  {T : Mixing.System G X}

structure Partial (T : Mixing.System G X) (F : J → Finset G) (C : J → Set X)
    (D : ℕ → Set X) (b : ℝ) (n : ℕ) where
  v : X → ℝ
  measurable : Measurable v
  past : ∀ x, (∃ k < n, x ∈ D k) → |v x| = 1
  future : ∀ x, (∀ k < n, x ∉ D k) → v x = b
  valid : ∀ i, (∫ x in C i, block T (F i) v x ∂T.measure) = b ^ (F i).card * T.measure.real (C i)

variable {F : J → Finset G} {C : J → Set X} {D : ℕ → Set X} {b : ℝ} {n : ℕ}

theorem Partial.finite (u : Partial T F C D b n) : (range u.v).Finite := by
  apply (show ({1,-1,b} : Set ℝ).Finite from ((finite_singleton b).insert (-1)).insert 1).subset
  rintro _ ⟨x,rfl⟩
  by_cases h : ∃ k < n, x ∈ D k
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (u.past x h) with h'|h' <;> simp [h']
  · push Not at h
    simp [u.future x h]

theorem Partial.bounded (u : Partial T F C D b n) (hb : b ∈ Icc (0:ℝ) 1) (x) :
    |u.v x| ≤ 1 := by
  by_cases h : ∃ k < n, x ∈ D k
  · exact (u.past x h).le
  · push Not at h
    rw [u.future x h,abs_of_nonneg hb.1]
    exact hb.2

def initial (T : Mixing.System G X) (F : J → Finset G) (C : J → Set X)
    (D : ℕ → Set X) (b : ℝ) : Partial T F C D b 0 where
  v := fun _ ↦ b
  measurable := measurable_const
  past := by simp
  future := fun _ _ ↦ rfl
  valid := by
    intro i
    simp [block,smul_eq_mul,mul_comm]

variable [StandardBorelSpace X] [Finite J]
theorem advance (hμ : ∀ x : X, T.measure {x} = 0) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : ∀ i, MeasurableSet (C i)) (hd : ∀ n, MeasurableSet (D n))
    (hdis : Pairwise (Function.onFun Disjoint D))
    (hsep : ∀ n i x, ∀ g ∈ F i, ∀ h ∈ F i, T.act g x ∈ D n → T.act h x ∈ D n → g = h)
    (n : ℕ) (u : Partial T F C D b n) :
    ∃ w : Partial T F C D b (n+1), ∀ x ∉ D n, w.v x = u.v x := by
  have hD (x : X) (hx : x ∈ D n) : u.v x = b :=
    u.future x fun k hk hy ↦ disjoint_left.mp (hdis (ne_of_lt hk)) hy hx
  obtain ⟨s,hm,hs,he⟩ := update_colour hμ hb F C hc (hd n) (hsep n) u.measurable u.finite
    (u.bounded hb) hD
  refine ⟨⟨(D n).piecewise s u.v, hm.piecewise (hd n) u.measurable,?_,?_,
    fun i ↦ (he i).trans (u.valid i)⟩,?_⟩
  · rintro x ⟨k,hk,hx⟩
    by_cases h : x ∈ D n
    · simp [h,hs]
    · have hkn : k ≠ n := fun h' ↦ h (h' ▸ hx)
      simp [h,u.past x ⟨k,by omega,hx⟩]
  · intro x hx
    simp [hx n (by omega),u.future x (fun k hk ↦ hx k (by omega))]
  · intro x hx
    simp [hx]

theorem realize [Infinite G] (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (hb : b ∈ Icc (0:ℝ) 1) (F : J → Finset G) (C : J → Set X)
    (hc : ∀ i, MeasurableSet (C i)) :
    ∃ v : X → ℝ, Measurable v ∧ (∀ x, |v x| = 1) ∧
      ∀ i, (∫ x in C i, block T (F i) v x ∂T.measure) = b ^ (F i).card * T.measure.real (C i) := by
  let _ := Fintype.ofFinite J
  obtain ⟨D,hd,hdis,hall,hsep⟩ := colours hfree (Finset.univ.biUnion F)
  have hh (i) : F i ⊆ Finset.univ.biUnion F := Finset.subset_biUnion_of_mem F (Finset.mem_univ i)
  choose nextStep hn using advance (point_mass_zero hfree) hb hc hd hdis
    (F := F) (fun n i x g hg h ha ↦ hsep n x g (hh i hg) h (hh i ha))
  let u : (n : ℕ) → Partial T F C D b n :=
    Nat.rec (motive := fun n ↦ Partial T F C D b n) (initial T F C D b) nextStep
  let B := ⋃ n, D n ∩ {x | (u (n+1)).v x = 1}
  have hB : MeasurableSet B := MeasurableSet.iUnion fun n ↦
    (hd n).inter (measurableSet_eq_fun (u _).measurable measurable_const)
  let v := B.piecewise (fun _ ↦ (1:ℝ)) (fun _ ↦ -1)
  have hv : Measurable v := measurable_const.piecewise hB measurable_const
  have hu (x) : |v x| = 1 := by by_cases h : x ∈ B <;> simp [v,h]
  have hev : ∀ᵐ x ∂T.measure, ∀ᶠ n in atTop, (u n).v x = v x := by
    filter_upwards [hall] with x hx
    obtain ⟨k,hk⟩ := hx
    have hiff : x ∈ B ↔ (u (k+1)).v x = 1 := by
      refine ⟨?_,fun h ↦ mem_iUnion.mpr ⟨k,hk,h⟩⟩
      intro h
      obtain ⟨l,hl,he⟩ := mem_iUnion.mp h
      obtain rfl : l = k := by
        by_contra ne
        exact disjoint_left.mp (hdis ne) hl hk
      exact he
    filter_upwards [eventually_ge_atTop (k+1)] with n hn'
    induction n, hn' using Nat.le_induction with
    | base =>
      have he := (u (k+1)).past x ⟨k,by omega,hk⟩
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with h|h <;> norm_num [v,Set.piecewise,hiff,h]
    | succ m hm ih =>
      have hx' : x ∉ D m := fun hx' ↦ disjoint_left.mp (hdis (show k ≠ m by omega)) hk hx'
      exact (hn m (u m) x hx').trans ih
  refine ⟨v,hv,hu,?_⟩
  intro i
  have hi : Tendsto (fun n ↦ ∫ x in C i, block T (F i) (u n).v x ∂T.measure) atTop
      (𝓝 (∫ x in C i, block T (F i) v x ∂T.measure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
      (fun n ↦ (block_measurable T _ (u n).measurable).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact block_bound T _ ((u n).bounded hb) _
    · have h : ∀ᵐ x ∂T.measure, ∀ g : F i, ∀ᶠ n in atTop,
          (u n).v (T.act g x) = v (T.act g x) :=
        ae_all_iff.mpr fun g ↦ (T.preserves g).quasiMeasurePreserving.ae hev
      filter_upwards [ae_restrict_of_ae h] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_all.mpr hx] with n hn'
      exact Finset.prod_congr rfl fun g hg ↦ (hn' ⟨g,hg⟩).symm
  exact tendsto_nhds_unique hi (tendsto_const_nhds.congr fun n ↦ ((u n).valid i).symm)

end LightMixing.Signs
end
end

/-! ## LightMixing.SignStep -/

/-! # One step in the construction of a mixing sign cocycle -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace LightMixing.Signs
variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
    {T : Mixing.System G X} {n : ℕ} {E : Finset G}

theorem difference_estimate {u v : X → ℝ} (hv : Measurable v) (hw : ∀ x, |v x| = 1)
    (g : G) :
    T.measure.real {x | signBoundary T (u*v) g x ≠ signBoundary T u g x} ≤
      2 * (1 - ∫ x, signBoundary T v g x ∂T.measure) := by
  refine (signBoundary_change hv hw g).trans ?_
  have h (x) : (v (T.act g x) - v x)^2 = 2 * (1 - signBoundary T v g x) := by
    rcases sign_alternative (hw x) with he|he <;>
      rcases sign_alternative (hw (T.act g x)) with he'|he' <;>
      norm_num [signBoundary,he,he']
  simp_rw [h]
  rw [integral_const_mul,integral_sub (integrable_const _) (signBoundary_integrable hv hw g),
    integral_const]
  simp

theorem build_step [Infinite G] [StandardBorelSpace X]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (w : Window E n) (H : Finset G) (hE : E ⊆ H)
    (A B : ℕ → Set X) (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i))
    {u : X → ℝ} (hm : Measurable u) (hu : ∀ x, |u x| = 1) :
    ∃ a : X → ℝ, Measurable a ∧ (∀ x, |a x| = 1) ∧
      (∀ g ∈ E, T.measure.real {x | signBoundary T a g x ≠ signBoundary T u g x} ≤
        2 * stageError n) ∧
      ∀ g ∈ H, ∀ i ≤ n, signedRectangle T g a (A i) (B i) =
        w.b ^ (edge w.F g).card * signedRectangle T g u (A i) (B i) := by
  let J := ↥H × Option (Fin (n+1) × Bool)
  let C (g : G) (i : ℕ) := A i ∩ T.act g ⁻¹' B i
  let D (g : G) := {x | signBoundary T u g x = 1}
  let L (j : J) := edge w.F j.1
  let P (j : J) : Set X := match j.2 with
    | none => univ
    | some (i,true) => C j.1 i ∩ D j.1
    | some (i,false) => C j.1 i \ D j.1
  have hc (g i) : MeasurableSet (C g i) := (ha i).inter ((T.preserves g).measurable (hb i))
  have hd (g) : MeasurableSet (D g) :=
    (signBoundary_measurable hm g) (measurableSet_singleton _)
  have hp (j) : MeasurableSet (P j) := by
    rcases j with ⟨g,_|⟨i,_|_⟩⟩
    · exact MeasurableSet.univ
    · exact (hc _ _).diff (hd _)
    · exact (hc _ _).inter (hd _)
  obtain ⟨s,hs,hs',h⟩ := realize hfree w.hb L P hp
  let v := block T w.F s
  have hv : Measurable v := block_measurable T _ hs
  have hv' : ∀ x, |v x| = 1 := block_unit T _ hs'
  refine ⟨u*v,hm.mul hv,fun x ↦ by simp [abs_mul,hu,hv'],?_,?_⟩
  · intro g hg
    refine (difference_estimate hv hv' g).trans ?_
    have he := h (⟨g,hE hg⟩,none)
    change (∫ x in univ, block T (edge w.F g) s x ∂T.measure) =
      w.b ^ (edge w.F g).card * T.measure.real univ at he
    rw [Measure.restrict_univ,probReal_univ,mul_one] at he
    unfold v
    rw [boundary_block _ hs',he]
    exact mul_le_mul_of_nonneg_left (w.small g hg) (by norm_num)
  · intro g hg i hi
    apply multiply_test (T := T) hm hu hv hv' g (hc g i)
    · unfold v
      rw [boundary_block _ hs']
      exact h (⟨g,hg⟩,some (⟨i,by omega⟩,true))
    · unfold v
      rw [boundary_block _ hs']
      exact h (⟨g,hg⟩,some (⟨i,by omega⟩,false))

end LightMixing.Signs
end
end

/-! ## LightMixing.SignSequence -/

/-! # A single sign cocycle with cofinite decay of all prescribed tests -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical
namespace LightMixing.Signs
variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
  {T : Mixing.System G X}

theorem rectangle_bound {u : X → ℝ} (hu : ∀ x, |u x| = 1) (g : G) (A B : Set X) :
    |signedRectangle T g u A B| ≤ 1 := by
  unfold signedRectangle
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  simp only [Real.norm_eq_abs,abs_mul,hu,setIntegral_const,smul_eq_mul,mul_one]
  simp

variable {E : ℕ → Finset G} (w : ∀ n, Window (E n) n)
def lags (n : ℕ) : Finset G :=
  (Finset.range (n+1)).biUnion fun k ↦ E k ∪ short (w k).F

theorem lags_mono : Monotone (lags w) := by
  intro m n h g hg
  obtain ⟨k,hk,hh⟩ := Finset.mem_biUnion.mp hg
  exact Finset.mem_biUnion.mpr ⟨k, Finset.range_mono (Nat.succ_le_succ h) hk, hh⟩

theorem lags_contains (n) : E n ∪ short (w n).F ⊆ lags w n :=
  fun _ h ↦ Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (by omega),h⟩

theorem stage_small (g : G) (n : ℕ) (A B : ℕ → Set X)
    {a : ℕ → X → ℝ} (hu : ∀ k x, |a k x| = 1)
    (h : ∀ k, g ∈ lags w (k+1) → ∀ i ≤ k, signedRectangle T g (a (k+1)) (A i) (B i) =
      (w k).b ^ (edge (w k).F g).card * signedRectangle T g (a k) (A i) (B i))
    (hn : g ∉ lags w n) (hm : g ∈ lags w (n+1)) {i} (hi : i ≤ n) :
    ∀ k ≥ n+1, |signedRectangle T g (a k) (A i) (B i)| ≤ stageError n := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have he : g ∉ short (w n).F := fun h' ↦ hn (lags_contains w n (Finset.mem_union_right _ h'))
    rw [h n hm i hi,abs_mul,abs_of_nonneg (pow_nonneg (w n).hb.1 _)]
    exact (mul_le_mul ((w n).large g he) (rectangle_bound (hu _) g _ _)
      (abs_nonneg _) (stageError_pos n).le).trans (by simp)
  | succ k hk ih =>
    rw [h k (lags_mono w (by omega : n+1 ≤ k+1) hm) i (by omega),
      abs_mul,abs_of_nonneg (pow_nonneg (w k).hb.1 _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (w k).hb.1 (w k).hb.2)).trans ih

theorem decay_tests [Countable G] [Infinite G] [StandardBorelSpace X]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (A B : ℕ → Set X) (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i)) :
    ∃ c : SignCocycle T, ∀ i, Tendsto
      (fun g ↦ ∫ x in A i ∩ T.act g ⁻¹' B i, c.val g x ∂T.measure) cofinite (𝓝 0) := by
  obtain ⟨a,ha'⟩ := exists_surjective_nat G
  let E (n : ℕ) := (Finset.range (n+1)).image a
  have hE (g : G) : ∀ᶠ n in atTop, g ∈ E n := by
    obtain ⟨i,rfl⟩ := ha' g
    filter_upwards [eventually_ge_atTop i] with n hn
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  let w (n) := Classical.choice (exists_window (E n) n)
  have hsub (n) : E n ⊆ lags w (n+1) := fun _ h ↦
    lags_mono w (Nat.le_succ _) (lags_contains w n (Finset.mem_union_left _ h))
  let V := {u : X → ℝ // Measurable u ∧ ∀ x, |u x| = 1}
  have step (n : ℕ) (u : V) : ∃ v : V,
      (∀ g ∈ E n, T.measure.real {x | signBoundary T v.val g x ≠ signBoundary T u.val g x} ≤
        2 * stageError n) ∧
      ∀ g ∈ lags w (n+1), ∀ i ≤ n, signedRectangle T g v.val (A i) (B i) =
        (w n).b ^ (edge (w n).F g).card * signedRectangle T g u.val (A i) (B i) := by
    obtain ⟨v,hm,hu,h⟩ := build_step hfree (w n) _ (hsub n) A B ha hb u.property.1 u.property.2
    exact ⟨⟨v,hm,hu⟩,h⟩
  choose f hf using step
  let u : ℕ → V := Nat.rec ⟨fun _ ↦ 1,measurable_const,fun _ ↦ abs_one⟩ f
  have hs (g) : Summable (fun n ↦ T.measure.real
      {x | signBoundary T (u (n+1)).val g x ≠ signBoundary T (u n).val g x}) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hE g)
    rw [← summable_nat_add_iff N]
    apply Summable.of_nonneg_of_le (fun n ↦ measureReal_nonneg) _
      ((summable_nat_add_iff N).mpr (stageError_summable.mul_left 2))
    intro n
    exact (hf (n+N) (u (n+N))).1 g (hN _ (by omega))
  obtain ⟨c,hc⟩ := cocycle_of_summable_changes (fun n ↦ (u n).property.1)
    (fun n ↦ (u n).property.2) hs
  refine ⟨c,?_⟩
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (stageError_summable.tendsto_atTop_zero.eventually_lt_const he)
  filter_upwards [(lags w (N+i)).finite_toSet.compl_mem_cofinite] with g hg
  have hn : ∃ n, g ∈ lags w (n+1) := (hE g).exists.imp fun n h ↦ hsub n h
  let n := Nat.find hn
  have he' : g ∈ lags w (n+1) := Nat.find_spec hn
  have hl : N+i ≤ n := by
    by_contra! h
    exact hg (lags_mono w h he')
  have hn' : g ∉ lags w n := by
    intro h
    by_cases h0 : n = 0
    · exact hg (lags_mono w (by omega : n ≤ N+i) h)
    · have h' : g ∈ lags w (n-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact h
      have hh : n ≤ n-1 := Nat.find_min' hn h'
      omega
  have hbound := stage_small (T := T) w g n A B (fun k ↦ (u k).property.2)
    (fun k ↦ (hf k (u k)).2 g) hn' he' (show i ≤ n by omega)
  have ht : Tendsto (fun k ↦ signedRectangle T g (u k).val (A i) (B i)) atTop
      (𝓝 (∫ x in A i ∩ T.act g ⁻¹' B i, c.val g x ∂T.measure)) := by
    refine tendsto_integral_of_dominated_convergence (F := fun k ↦ signBoundary T (u k).val g)
      (fun _ ↦ (1:ℝ)) (fun k ↦ (signBoundary_measurable (u k).property.1 g).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro k
      filter_upwards with x
      rw [Real.norm_eq_abs,signBoundary_abs (u k).property.2]
    · filter_upwards [ae_restrict_of_ae hc] with x hx
      exact tendsto_const_nhds.congr' ((hx g).mono fun _ h ↦ h.symm)
  rw [Real.dist_eq,sub_zero]
  exact (le_of_tendsto ht.abs (eventually_atTop.mpr ⟨n+1,hbound⟩)).trans_lt (hN n (by omega))

end LightMixing.Signs
end
end

/-! ## LightMixing.SignDecay -/

/-! # Cofinite decay on all rectangles and the weighted representation -/

section
noncomputable section
open MeasureTheory Set Filter Mixing
open scoped Topology Classical symmDiff
namespace LightMixing
variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}

def SignCocycle.Decays (c : SignCocycle T) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun g ↦ ∫ x in A ∩ T.act g ⁻¹' B, c.val g x ∂T.measure) cofinite (𝓝 0)

theorem exists_decaying_cocycle [Countable G] [Infinite G] [StandardBorelSpace X]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x) :
    ∃ c : SignCocycle T, c.Decays := by
  obtain ⟨𝒜,hcount,hd⟩ := exists_countable_measureDense T.measure
  let _ := hcount.to_subtype
  let _ : Nonempty 𝒜 := hd.nonempty.to_subtype
  obtain ⟨r,hr⟩ := exists_surjective_nat (𝒜 × 𝒜)
  obtain ⟨c,hc⟩ := Signs.decay_tests hfree (fun i ↦ (r i).1.val) (fun i ↦ (r i).2.val)
    (fun i ↦ hd.measurable _ (r i).1.property) (fun i ↦ hd.measurable _ (r i).2.property)
  refine ⟨c,?_⟩
  intro A B ha hb
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hap (P : Set X) (hp : MeasurableSet P) :
      ∃ C : 𝒜, T.measure.real (P ∆ C.val) < ε / 4 := by
    obtain ⟨C,hC,hδ⟩ := hd.approx P hp (measure_ne_top _ _) (ε / 4) (by positivity)
    refine ⟨⟨C,hC⟩, ?_⟩
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hδ
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 4)] at hh
  obtain ⟨C,hC⟩ := hap A ha
  obtain ⟨D,hD⟩ := hap B hb
  obtain ⟨i,hi⟩ := hr (C,D)
  have h := hc i
  rw [hi] at h
  have hm := hd.measurable _ C.property
  have hn := hd.measurable _ D.property
  filter_upwards [Metric.tendsto_nhds.mp h (ε / 2) (by positivity)] with g hg
  refine (dist_triangle _ (∫ x in C.val ∩ T.act g ⁻¹' D.val, c.val g x ∂T.measure) _).trans_lt ?_
  apply (add_lt_add_of_le_of_lt _ hg).trans_le (show ε / 2 + ε / 2 ≤ ε by linarith)
  rw [Real.dist_eq]
  have ht := (T.preserves g).measurable
  apply (signed_test_perturbation (μ := T.measure) (c.measurable g)
    (fun x ↦ (c.abs_eq g x).le) (ha.inter (ht hb)) (hm.inter (ht hn))).trans
  refine le_trans ?_ (show T.measure.real (A ∆ C.val) + T.measure.real (B ∆ D.val) ≤ ε / 2 by
    linarith)
  rw [← (T.preserves g).measureReal_preimage (hb.symmDiff hn).nullMeasurableSet]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro x hx
  simp only [mem_symmDiff,mem_inter_iff,mem_preimage,mem_union] at hx ⊢
  tauto

namespace SignCocycle
variable (c : SignCocycle T)
def weighted (g : G) : Lp ℂ 2 T.measure →L[ℂ] Lp ℂ 2 T.measure :=
  (realMultiplier T.measure (c.val g) (c.measurable g)
    (fun x ↦ (c.abs_eq g x).le)).comp (T.koopmanRep g).toContinuousLinearEquiv.toContinuousLinearMap

theorem weighted_apply (g : G) (v : Lp ℂ 2 T.measure) :
    ⇑(c.weighted g v) =ᵐ[T.measure] fun x ↦ (c.val g x : ℂ) * v (T.act g x) := by
  refine (realMultiplier_apply (hm := c.measurable g)
    (hb := fun x ↦ (c.abs_eq g x).le) (T.koopmanRep g v)).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving v (T.preserves g)] with x hx
  exact congrArg (fun z ↦ (c.val g x : ℂ) * z) hx

theorem weighted_bound (g : G) : ‖c.weighted g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have h := realMultiplier_bound T.measure (c.val g) (c.measurable g) (fun x ↦ (c.abs_eq g x).le)
  refine (ContinuousLinearMap.le_of_opNorm_le _ h (T.koopmanRep g v)).trans ?_
  rw [one_mul,LinearIsometryEquiv.norm_map]

theorem weighted_decay (h : c.Decays) :
    Tendsto (fun g ↦ ContinuousLinearMapWOT.ofCLM (c.weighted g)) cofinite (𝓝 0) := by
  apply wot_of_event_coefficients T (Q := 0) c.weighted_bound
  intro A B ha hb
  simp only [zero_apply,inner_zero_right]
  have he (g : G) := weightedComposition_coefficient (T.preserves g)
    (U := c.weighted g) (c.weighted_apply g) ha hb
  simp_rw [he]
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp (h A B ha hb)

end SignCocycle
end LightMixing
end
end

/-! ## LightMixing.OddMixing -/

/-! # The mixing half of the binary extension -/

section
noncomputable section
open MeasureTheory Filter Mixing
open scoped Topology
namespace LightMixing.SignCocycle
variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
  (c : SignCocycle T)

theorem oddLift_weighted (g : G) (f : Lp ℂ 2 T.measure) :
    c.system.koopmanRep g (c.oddLift f) = c.oddLift (c.weighted g f) := by
  apply Lp.ext
  have h : ⇑(c.system.koopmanRep g (c.oddLift f)) =ᵐ[c.system.measure]
      fun z ↦ c.oddLift f (c.act g z) := Lp.coeFn_compMeasurePreserving _ (c.system.preserves g)
  refine h.trans (EventuallyEq.trans ?_ (c.oddLift_apply _).symm)
  filter_upwards [(c.system.preserves g).quasiMeasurePreserving.ae (c.oddLift_apply f),
    c.projection.preserves.quasiMeasurePreserving.ae (c.weighted_apply g f)] with z hz hx
  change c.oddLift f (c.act g z) = (parity (c.act g z) : ℂ) * f (T.act g z.1) at hz
  change c.weighted g f z.1 = (c.val g z.1 : ℂ) * f (T.act g z.1) at hx
  rw [hz,hx,c.parity_act,Complex.ofReal_mul,mul_assoc]

theorem odd_mixing (h : c.Decays) : c.binary.OddMixing := by
  intro v hv w
  obtain ⟨f,rfl⟩ := c.oddLift_range v hv
  simp_rw [c.oddLift_weighted]
  let d := (InnerProductSpace.toDual ℂ _ w).comp c.oddLift
  have ht := ((ContinuousLinearMapWOT.continuous_dual_apply f d).tendsto _).comp (c.weighted_decay h)
  change Tendsto _ _ (𝓝 (d 0)) at ht
  rw [map_zero] at ht
  exact ht

theorem exists_odd_mixing [Countable G] [Infinite G] [StandardBorelSpace X]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x) :
    ∃ c : SignCocycle T, c.binary.OddMixing := by
  obtain ⟨c,hc⟩ := exists_decaying_cocycle hfree
  exact ⟨c,c.odd_mixing hc⟩

end LightMixing.SignCocycle
end
end
