module

public import LightMixing.Cocycles
public import LightMixing.IntervalConstruction

@[expose] public section

/-! ## LightMixing.FairMoments -/

/-! # Exact Bernoulli moments from finite sign tests -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace LightMixing.Fair
open Signs
variable {G X J : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}

theorem block_int (T : Mixing.System G X) (F : Finset G)
    {v : X → ℝ} (hm : Measurable v) (hb : ∀ x, |v x| ≤ 1) :
    Integrable (block T F v) T.measure :=
  (integrable_const (1:ℝ)).mono' (block_measurable T F hm).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact block_bound T F hb x)

theorem bernoulli [Infinite G] [StandardBorelSpace X] [Finite J]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    {b : ℝ} (hb : b ∈ Icc (1/2:ℝ) 1) (F : J → Finset G) (C : J → Set X)
    (hc : ∀ i, MeasurableSet (C i)) :
    ∃ v : X → ℝ, Measurable v ∧ (∀ x, v x = 0 ∨ v x = 1) ∧
      ∀ i, (∫ x in C i, block T (F i) v x ∂T.measure) = b ^ (F i).card * T.measure.real (C i) := by
  let K := Σ i : J, ↥(F i).powerset
  have hd : 2*b-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  obtain ⟨u,hm,hu,h⟩ := realize hfree hd (fun k : K ↦ k.2.val) (fun k ↦ C k.1) (fun _ ↦ hc _)
  let v (x : X) := (u x + 1)/2
  refine ⟨v,(hm.add measurable_const).div_const _,?_,?_⟩
  · intro x
    rcases sign_alternative (hu x) with he|he <;> norm_num [v,he]
  intro i
  have he (x) : block T (F i) v x =
      (∑ D ∈ (F i).powerset, block T D u x) / 2^(F i).card := by
    simp only [block,v,Finset.prod_div_distrib,Finset.prod_add_one,Finset.prod_const]
  have hv : ∑ D ∈ (F i).powerset, (2*b-1)^D.card = (2*b)^(F i).card := by
    simpa only [sub_add_cancel,Finset.prod_const] using
      (Finset.prod_add_one (f := fun _ : G ↦ 2*b-1) (F i)).symm
  simp_rw [he]
  rw [integral_div,integral_finsetSum (f := fun D ↦ block T D u)
    _ (fun D _ ↦ (block_int T D hm (fun x ↦ (hu x).le)).integrableOn)]
  have eq : ∀ D ∈ (F i).powerset, (∫ x in C i, block T D u x ∂T.measure) =
      (2*b-1)^D.card * T.measure.real (C i) := fun D hD ↦ h ⟨i,D,hD⟩
  rw [Finset.sum_congr rfl eq,← Finset.sum_mul,hv,mul_pow]
  field_simp

end LightMixing.Fair
end
end

/-! ## LightMixing.FairWindow -/

/-! # Unbiased binary blocks with exactly zero distant correlations -/

section
noncomputable section
open Filter Finset
open scoped Topology Classical symmDiff
namespace LightMixing.Fair
open Signs
variable {G : Type*} [CommGroup G]

def across (F : Finset G) (g : G) := F.image (fun x ↦ x * g)
def weight (F : Finset G) (b : ℝ) (g : G) := 4*b^(F ∪ across F g).card - 1

theorem across_card (F : Finset G) (g : G) : (across F g).card = F.card :=
  card_image_of_injective _ (mul_left_injective g)

structure Pack (E : Finset G) (n : ℕ) where
  F : Finset G
  b : ℝ
  hb : b ∈ Set.Icc (1/2:ℝ) 1
  half : b^F.card = 1/2
  small : ∀ g ∈ E, 1 - weight F b g ≤ stageError n

theorem Pack.zero {E : Finset G} {n : ℕ} (w : Pack E n) {g : G} (hg : g ∉ short w.F) :
    weight w.F w.b g = 0 := by
  have hd : Disjoint w.F (across w.F g) := by
    rw [Finset.disjoint_left]
    intro x hx hh
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
    exact hg (mem_image.mpr ⟨(y,y*g),mem_product.mpr ⟨hy,hx⟩,inv_mul_cancel_left _ _⟩)
  rw [weight,card_union_of_disjoint hd,across_card,pow_add,w.half]
  norm_num

def first : Pack (∅ : Finset G) 0 :=
  ⟨{1},1/2,⟨le_rfl,by norm_num⟩,by simp,by simp⟩

theorem pack_exists (E : Finset G) (n : ℕ) : Nonempty (Pack E n) := by
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  have hr1 : r ≤ 1 := by norm_num [r]
  have ht : Tendsto (fun x : ℝ ↦ 1 - r ^ x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ 1 - r ^ x) 0 :=
      continuousAt_const.sub (continuousAt_const.rpow continuousAt_id (Or.inl hr.ne'))
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ioi 0)
  obtain ⟨δ,hδ,hb⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    (ht.eventually_lt_const (half_pos (stageError_pos n)))).exists
  obtain ⟨F,hF,h⟩ := abelian_folner_window E (show 0 < δ from hδ)
  have hpos : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr hF
  let b := r ^ (1 / (F.card:ℝ))
  have hp : 0 ≤ b := (Real.rpow_pos_of_pos hr _).le
  have h1 : b ≤ 1 := Real.rpow_le_one hr.le hr1 (by positivity)
  have h2 : r ≤ b := by
    have hle : (1:ℝ) ≤ F.card := by exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr hF)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr1
      (show 1/(F.card:ℝ) ≤ 1 by rw [div_le_iff₀ hpos]; linarith)
  have he (k : ℕ) : b ^ k = r ^ ((k:ℝ) / (F.card:ℝ)) := by
    unfold b
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    ring
  have hhalf : b ^ F.card = 1/2 := by rw [he,div_self hpos.ne',Real.rpow_one]
  refine ⟨⟨F,b,⟨h2,h1⟩,hhalf,?_⟩⟩
  intro g hg
  have hs : F ∪ across F g ⊆ F ∪ edge F g := by
    intro x hx
    rcases mem_union.mp hx with hh|hh
    · exact mem_union_left _ hh
    by_cases hm : x ∈ F
    · exact mem_union_left _ hm
    · exact mem_union_right _ (by rw [edge,Finset.symmDiff_def]
                                  exact mem_union_right _ (mem_sdiff.mpr ⟨hh,hm⟩))
  have hu := pow_le_pow_of_le_one hp h1 ((card_le_card hs).trans (card_union_le _ _))
  rw [pow_add,hhalf,he (edge F g).card] at hu
  have hx := Real.rpow_le_rpow_of_exponent_ge hr hr1 ((div_le_iff₀ hpos).mpr (h g hg))
  unfold weight
  unfold edge at hu
  linarith

end LightMixing.Fair
end
end

/-! ## LightMixing.FairTests -/

/-! # A balanced sign with prescribed local covariance -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace LightMixing.Fair
open Signs
variable {G X J : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}
    {n : ℕ} {E : Finset G}

theorem zero_or_one (F : Finset G) {v : X → ℝ} (hv : ∀ x, v x = 0 ∨ v x = 1) (x : X) :
    block T F v x = 0 ∨ block T F v x = 1 := by
  by_cases h : ∃ g ∈ F, v (T.act g x) = 0
  · obtain ⟨g,hg,he⟩ := h
    exact .inl (Finset.prod_eq_zero hg he)
  · exact .inr (Finset.prod_eq_one fun g hg ↦ (hv _).resolve_left (fun he ↦ h ⟨g,hg,he⟩))

theorem binary_mul (F D : Finset G) {v : X → ℝ} (hv : ∀ x, v x = 0 ∨ v x = 1) (x : X) :
    block T F v x * block T D v x = block T (F ∪ D) v x := by
  by_cases h : ∃ g ∈ F ∩ D, v (T.act g x) = 0
  · obtain ⟨g,hg,he⟩ := h
    have h₁ := (Finset.mem_inter.mp hg).1
    have h₂ : block T F v x = 0 := Finset.prod_eq_zero h₁ he
    rw [h₂,zero_mul]
    exact (Finset.prod_eq_zero (Finset.mem_union_left _ h₁) he).symm
  have hn : block T (F ∩ D) v x = 1 :=
    Finset.prod_eq_one fun g hg ↦ (hv _).resolve_left (fun he ↦ h ⟨g,hg,he⟩)
  unfold block at hn ⊢
  rw [← Finset.prod_union_inter,hn,mul_one]

def balanced (T : Mixing.System G X) (F : Finset G) (s : X → ℝ) (x : X) :=
  2 * block T F s x - 1

theorem balanced_boundary (F : Finset G) {v : X → ℝ} (hv : ∀ x, v x = 0 ∨ v x = 1)
    (g : G) (x : X) :
    signBoundary T (balanced T F v) g x =
      4 * block T (F ∪ across F g) v x - 2 * block T F v x - 2 * block T (across F g) v x + 1 := by
  have he : block T F v (T.act g x) = block T (across F g) v x := by
    unfold block across
    rw [Finset.prod_image (mul_left_injective g).injOn]
    simp [T.act_mul]
  rw [signBoundary,balanced,balanced,he,← binary_mul F _ hv]
  ring

theorem balanced_tests [Infinite G] [StandardBorelSpace X] [Finite J]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x) (w : Pack E n)
    (g : J → G) (C : J → Set X) (hc : ∀ i, MeasurableSet (C i)) :
    ∃ v : X → ℝ, Measurable v ∧ (∀ x, |v x| = 1) ∧
      ∀ i, (∫ x in C i, signBoundary T v (g i) x ∂T.measure) =
        weight w.F w.b (g i) * T.measure.real (C i) := by
  let L : J × Option Bool → Finset G := fun (i,t) ↦ match t with
    | none => w.F ∪ across w.F (g i)
    | some false => w.F
    | some true => across w.F (g i)
  obtain ⟨v,hm,hv,h⟩ := bernoulli hfree w.hb L (fun z ↦ C z.1) (fun _ ↦ hc _)
  refine ⟨balanced T w.F v,(measurable_const.mul (block_measurable T w.F hm)).sub measurable_const,?_,?_⟩
  · intro x
    rcases zero_or_one (T := T) w.F hv x with hh|hh <;> norm_num [balanced,hh]
  intro i
  have hu (F) : Integrable (block T F v) T.measure :=
    block_int _ _ hm (fun x ↦ by rcases hv x with hh|hh <;> norm_num [hh])
  let A := across w.F (g i)
  have hu' (a : ℝ) (F) : Integrable (fun x ↦ a * block T F v x) T.measure := (hu F).const_mul _
  have h₁ : Integrable (fun x ↦ 4 * block T (w.F ∪ A) v x - 2 * block T w.F v x) T.measure :=
    (hu' _ _).sub (hu' _ _)
  have h₂ : Integrable (fun x ↦ 4 * block T (w.F ∪ A) v x - 2 * block T w.F v x -
      2 * block T A v x) T.measure := h₁.sub (hu' _ _)
  have p₁ := h (i,none)
  have p₂ := h (i,some false)
  have p₃ := h (i,some true)
  simp only [L,across_card,w.half] at p₁ p₂ p₃
  simp_rw [balanced_boundary _ hv]
  rw [integral_add h₂.integrableOn (integrable_const _),
    integral_sub h₁.integrableOn (hu' _ _).integrableOn,
    integral_sub (hu' _ _).integrableOn (hu' _ _).integrableOn,
    integral_const_mul,integral_const_mul,integral_const_mul,
    p₁,p₂,p₃,setIntegral_const,smul_eq_mul]
  unfold weight
  ring

end LightMixing.Fair
end
end

/-! ## LightMixing.FairStep -/

/-! # One step in the construction of a mixing sign cocycle -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace LightMixing.Fair
open Signs
variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
    {T : Mixing.System G X} {n : ℕ} {E : Finset G}

theorem build_step [Infinite G] [StandardBorelSpace X]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (w : Pack E n) (H : Finset G) (hE : E ⊆ H)
    (A B : ℕ → Set X) (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i))
    {u : X → ℝ} (hm : Measurable u) (hu : ∀ x, |u x| = 1) :
    ∃ a : X → ℝ, Measurable a ∧ (∀ x, |a x| = 1) ∧
      (∀ g ∈ E, T.measure.real {x | signBoundary T a g x ≠ signBoundary T u g x} ≤
        2 * stageError n) ∧
      ∀ g ∈ H, ∀ i ≤ n, signedRectangle T g a (A i) (B i) =
        weight w.F w.b g * signedRectangle T g u (A i) (B i) := by
  let J := ↥H × Option (Fin (n+1) × Bool)
  let C (g : G) (i : ℕ) := A i ∩ T.act g ⁻¹' B i
  let D (g : G) := {x | signBoundary T u g x = 1}
  let L (j : J) : G := j.1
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
  obtain ⟨v,hv,hv',h⟩ := balanced_tests hfree w L P hp
  refine ⟨u*v,hm.mul hv,fun x ↦ by simp [abs_mul,hu,hv'],?_,?_⟩
  · intro g hg
    refine (difference_estimate hv hv' g).trans ?_
    have he := h (⟨g,hE hg⟩,none)
    change (∫ x in univ, signBoundary T v g x ∂T.measure) =
      weight w.F w.b g * T.measure.real univ at he
    rw [Measure.restrict_univ,probReal_univ,mul_one] at he
    rw [he]
    exact mul_le_mul_of_nonneg_left (w.small g hg) (by norm_num)
  · intro g hg i hi
    apply multiply_test (T := T) hm hu hv hv' g (hc g i)
    · exact h (⟨g,hg⟩,some (⟨i,by omega⟩,true))
    · exact h (⟨g,hg⟩,some (⟨i,by omega⟩,false))

end LightMixing.Fair
end
end

/-! ## LightMixing.FairSequence -/

/-! # A single sign cocycle with cofinite decay of all prescribed tests -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical
namespace LightMixing.Fair
open Signs
variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
  {T : Mixing.System G X}

variable {E : ℕ → Finset G} (w : ∀ n, Pack (E n) n)
def lags (n : ℕ) : Finset G :=
  (Finset.range (n+1)).biUnion fun k ↦ E k ∪ short (w k).F

theorem lags_mono : Monotone (lags w) := by
  intro m n h g hg
  obtain ⟨k,hk,hh⟩ := Finset.mem_biUnion.mp hg
  exact Finset.mem_biUnion.mpr ⟨k, Finset.range_mono (Nat.succ_le_succ h) hk, hh⟩

theorem lags_contains (n) : E n ∪ short (w n).F ⊆ lags w n :=
  fun _ h ↦ Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (by omega),h⟩

theorem stage_zero (g : G) (n : ℕ) (A B : ℕ → Set X)
    {a : ℕ → X → ℝ}
    (h : ∀ k, g ∈ lags w (k+1) → ∀ i ≤ k, signedRectangle T g (a (k+1)) (A i) (B i) =
      weight (w k).F (w k).b g * signedRectangle T g (a k) (A i) (B i))
    (hn : g ∉ lags w n) (hm : g ∈ lags w (n+1)) {i} (hi : i ≤ n) :
    ∀ k ≥ n+1, signedRectangle T g (a k) (A i) (B i) = 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have he : g ∉ short (w n).F := fun h' ↦ hn (lags_contains w n (Finset.mem_union_right _ h'))
    rw [h n hm i hi,(w n).zero he,zero_mul]
  | succ k hk ih =>
    rw [h k (lags_mono w (by omega : n+1 ≤ k+1) hm) i (by omega),ih,mul_zero]

theorem decay_tests [Countable G] [Infinite G] [StandardBorelSpace X]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (A B : ℕ → Set X) (ha : ∀ i, MeasurableSet (A i)) (hb : ∀ i, MeasurableSet (B i)) :
    ∃ c : SignCocycle T, ∃ K : ℕ → Finset G, K 0 = {1} ∧ ∀ i, ∀ g ∉ K i,
      (∫ x in A i ∩ T.act g ⁻¹' B i, c.val g x ∂T.measure) = 0 := by
  obtain ⟨a,ha'⟩ := exists_surjective_nat G
  let E (n : ℕ) := (Finset.range n).image a
  have hE (g : G) : ∀ᶠ n in atTop, g ∈ E n := by
    obtain ⟨i,rfl⟩ := ha' g
    filter_upwards [eventually_gt_atTop i] with n hn
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  let w : ∀ n, Pack (E n) n := fun n ↦ match n with
    | 0 => first
    | k+1 => Classical.choice (pack_exists (E (k+1)) (k+1))
  have hbase : lags w 0 = {1} := by
    simp [lags,w,E,first,short]
  have hsub (n) : E n ⊆ lags w (n+1) := fun _ h ↦
    lags_mono w (Nat.le_succ _) (lags_contains w n (Finset.mem_union_left _ h))
  let V := {u : X → ℝ // Measurable u ∧ ∀ x, |u x| = 1}
  have step (n : ℕ) (u : V) : ∃ v : V,
      (∀ g ∈ E n, T.measure.real {x | signBoundary T v.val g x ≠ signBoundary T u.val g x} ≤
        2 * stageError n) ∧
      ∀ g ∈ lags w (n+1), ∀ i ≤ n, signedRectangle T g v.val (A i) (B i) =
        weight (w n).F (w n).b g * signedRectangle T g u.val (A i) (B i) := by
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
  refine ⟨c,lags w,hbase,?_⟩
  intro i g hg
  have hn : ∃ n, g ∈ lags w (n+1) := (hE g).exists.imp fun n h ↦ hsub n h
  let n := Nat.find hn
  have he' : g ∈ lags w (n+1) := Nat.find_spec hn
  have hl : i ≤ n := by
    by_contra! h
    exact hg (lags_mono w h he')
  have hn' : g ∉ lags w n := by
    intro h
    by_cases h0 : n = 0
    · exact hg (lags_mono w (by omega : n ≤ i) h)
    · have h' : g ∈ lags w (n-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact h
      have hh : n ≤ n-1 := Nat.find_min' hn h'
      omega
  have hbound := stage_zero (T := T) w g n A B (a := fun k ↦ (u k).val)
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
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (eventually_atTop.mpr ⟨n+1,fun k hk ↦ (hbound k hk).symm⟩))

end LightMixing.Fair
end
end

/-! ## LightMixing.FairDecay -/

/-! # A mixing sign extension with a wandering unit vector -/

section
noncomputable section
open MeasureTheory Set Filter Mixing
open scoped Topology Classical symmDiff
namespace LightMixing
variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}

def SignCocycle.Fair (c : SignCocycle T) : Prop :=
  ∀ g : G, g ≠ 1 → (∫ x, c.val g x ∂T.measure) = 0

theorem exists_fair_cocycle [Countable G] [Infinite G] [StandardBorelSpace X]
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x) :
    ∃ c : SignCocycle T, c.Decays ∧ c.Fair := by
  obtain ⟨𝒜,hcount,hd⟩ := exists_countable_measureDense T.measure
  let _ := hcount.to_subtype
  let _ : Nonempty 𝒜 := hd.nonempty.to_subtype
  obtain ⟨r,hr⟩ := exists_surjective_nat (𝒜 × 𝒜)
  let A : ℕ → Set X := fun k ↦ Nat.casesOn k univ (fun i ↦ (r i).1.val)
  let B : ℕ → Set X := fun k ↦ Nat.casesOn k univ (fun i ↦ (r i).2.val)
  have ha (i) : MeasurableSet (A i) := by
    cases i with
    | zero => exact MeasurableSet.univ
    | succ k => exact hd.measurable _ (r k).1.property
  have hb (i) : MeasurableSet (B i) := by
    cases i with
    | zero => exact MeasurableSet.univ
    | succ k => exact hd.measurable _ (r k).2.property
  obtain ⟨c,K,hK,hc⟩ := Fair.decay_tests hfree A B ha hb
  refine ⟨c,?_,?_⟩
  swap
  ·
    intro g hg
    have hh := hc 0 g (by simpa [hK] using hg)
    change (∫ x in univ ∩ T.act g ⁻¹' univ, c.val g x ∂T.measure) = 0 at hh
    simpa using hh
  have hdec (i : ℕ) : Tendsto (fun g ↦ ∫ x in (r i).1.val ∩ T.act g ⁻¹' (r i).2.val,
      c.val g x ∂T.measure) cofinite (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(K (i+1)).finite_toSet.compl_mem_cofinite] with g hg
    exact (hc (i+1) g hg).symm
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
  have h := hdec i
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

end LightMixing
end
end

/-! ## LightMixing.FairOrbit -/

/-! # An orthonormal orbit in the odd Koopman space

The cyclic subspace of the parity function is the regular representation.
For integer actions this is a Lebesgue spectral component.
-/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical
namespace LightMixing
variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}

def Wandering (S : Mixing.System G X) : Prop :=
  ∃ v : meanZero S.measure, Orthonormal ℂ (fun g ↦ S.koopmanZeroRep g v)

namespace SignCocycle
variable (c : SignCocycle T)

def signVector := c.oddLift (constantOne T.measure)

theorem signVector_ae :
    ⇑c.signVector =ᵐ[c.system.measure] fun z ↦ (parity z : ℂ) := by
  refine (c.oddLift_apply (constantOne T.measure)).trans ?_
  filter_upwards [c.projection.preserves.quasiMeasurePreserving.ae
    (Lp.coeFn_const 2 T.measure (1:ℂ))] with z hz
  change constantOne T.measure z.1 = 1 at hz
  rw [hz,mul_one]

theorem signVector_centered : c.signVector ∈ meanZero c.system.measure := by
  let F := c.binary.flip
  have h : F.pullback c.signVector = -c.signVector := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ F.preserves).trans ?_
    filter_upwards [c.signVector_ae,F.preserves.quasiMeasurePreserving.ae c.signVector_ae,
      Lp.coeFn_neg c.signVector] with z hz hF hn
    rw [Function.comp_apply,hF,hn,Pi.neg_apply,hz]
    change (parity (z.1,!z.2) : ℂ) = -(parity z : ℂ)
    rcases z with ⟨_,_|_⟩ <;> norm_num [parity]
  rw [meanZero,Submodule.mem_orthogonal_singleton_iff_inner_right]
  have he := F.pullback.inner_map_map (constantOne c.system.measure) c.signVector
  rw [F.pullback_one,h,inner_neg_right] at he
  exact neg_eq_self.mp he

theorem signVector_coeff (g : G) :
    inner ℂ c.signVector (c.system.koopmanRep g c.signVector) =
      ((∫ x, c.val g x ∂T.measure : ℝ) : ℂ) := by
  have h : ⇑(c.system.koopmanRep g c.signVector) =ᵐ[c.system.measure]
      c.signVector ∘ c.system.act g := Lp.coeFn_compMeasurePreserving _ (c.system.preserves g)
  rw [L2.inner_def,← integral_complex_ofReal]
  have hm : StronglyMeasurable (fun x ↦ (c.val g x : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp (c.measurable g)).stronglyMeasurable
  have hmap := integral_map c.projection.preserves.aemeasurable
    (hm.aestronglyMeasurable (μ := c.system.measure.map c.projection.toFun))
  rw [c.projection.preserves.map_eq] at hmap
  rw [hmap]
  apply integral_congr_ae
  filter_upwards [h,c.signVector_ae,(c.system.preserves g).quasiMeasurePreserving.ae
    c.signVector_ae] with z hz hx hy
  rw [hz,Function.comp_apply,hy,hx]
  change inner ℂ (parity z : ℂ) (parity (c.act g z) : ℂ) = (c.val g z.1 : ℂ)
  rw [c.parity_act]
  rcases z with ⟨_,_|_⟩ <;> simp [parity]

theorem wandering (hf : c.Fair) : Wandering c.system := by
  refine ⟨⟨c.signVector,c.signVector_centered⟩,?_⟩
  rw [orthonormal_iff_ite]
  intro g k
  change inner ℂ (c.system.koopmanRep g c.signVector) (c.system.koopmanRep k c.signVector) = _
  have he (k : G) : c.system.koopmanRep g⁻¹ (c.system.koopmanRep k c.signVector) =
      c.system.koopmanRep (g⁻¹*k) c.signVector := by rw [map_mul]; rfl
  rw [← (c.system.koopmanRep g⁻¹).inner_map_map,he,he,inv_mul_cancel,map_one]
  change inner ℂ c.signVector (c.system.koopmanRep (g⁻¹*k) c.signVector) = _
  rw [c.signVector_coeff]
  by_cases h : g = k
  · subst k
    have he (x : X) : c.val 1 x = 1 := by
      have ht := c.cocycle 1 1 x
      rw [one_mul,T.act_one,id_eq,sign_square (c.abs_eq 1 x)] at ht
      exact ht
    simp [he]
  · rw [hf _ (mt inv_mul_eq_one.mp h)]
    simp [h]

end SignCocycle
end LightMixing
end
end

/-! ## LightMixing.FairExtensions -/

/-! # Strengthening Theorem 5.2 by a Lebesgue spectral component -/

section
noncomputable section
open MeasureTheory Set Filter Mixing
open scoped Topology Classical
namespace LightMixing
variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}

variable [Countable G] [Infinite G] [StandardBorelSpace X]

theorem proper_wandering_extensions
    (hfree : ∀ᵐ x ∂T.measure, ∀ g : G, g ≠ 1 → T.act g x ≠ x)
    (hm : IsMildlyMixing T.koopmanZeroRep)
    (hg : T.IsSupportGenerated (freeUltrafilters G))
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    {a : G} (ha : a ≠ 1)
    (hbase : ∀ v, ultrafilterOperator T.koopmanRep p v = (1/2:ℝ) • (v + T.koopmanRep a v)) :
    ∃ (c : SignCocycle T) (d : SignCocycle c.system),
      Wandering c.system ∧ c.binary.OddMixing ∧ IsMildlyMixing c.system.koopmanZeroRep ∧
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
  obtain ⟨c,hdec,hfair⟩ := exists_fair_cocycle hfree
  have hc := c.odd_mixing hdec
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
  exact ⟨c,d,c.wandering hfair,hc,hmc,d.mild_of_quarter hmc q hq',hgen,
    d.projection.inSupportClosure (Mixing.System.inSupportClosure_of_generated hgen),
    c.binary.not_generated hc,fun _ hA ↦ c.binary.support_iff hc hg hA,hlim,q,hq,hq'⟩

end LightMixing

namespace LightMixing.ThreeCut.Model

local instance : Countable Z := Multiplicative.toAdd.injective.countable

theorem extensions_with_spectrum (e : ℕ → Bool) :
    ∃ c : SignCocycle (system e), Middle c ∧ Wandering c.system := by
  have hf : ∀ᵐ x ∂(system e).measure, ∀ g : Z, g ≠ 1 → (system e).act g x ≠ x := by
    filter_upwards [(data e).free] with x hx
    exact fun g hg ↦ hx g.toAdd hg
  obtain ⟨c,b,hw,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,_⟩ :=
    proper_wandering_extensions hf (data e).mild ((data e).full (data e).free)
      limit_free (by decide : Multiplicative.ofAdd (1:ℤ) ≠ 1) (data e).half_sum
  exact ⟨c,⟨h₁,h₂,⟨b,h₃,h₄⟩,h₅,h₆,h₇,h₈⟩,hw⟩

theorem continuum_with_lebesgue_component :
    ∃ c : (a : ℕ → Bool) → SignCocycle (system (spread a)),
      (∀ a, Middle (c a) ∧ Wandering (c a).system) ∧ Function.Injective (fun a ↦ (c a).system) ∧
      Pairwise fun a b ↦ Mixing.Disjoint (c a).system (c b).system := by
  choose c hc using fun a ↦ extensions_with_spectrum (spread a)
  have hd : Pairwise fun a b ↦ Mixing.Disjoint (c a).system (c b).system :=
    fun a b h ↦ pairwise_middle _ _ (hc a).1.1 (hc b).1.1 (data _).mild (data _).mild (continuum_bases h)
  refine ⟨c,hc,?_,hd⟩
  intro a b he
  change (c a).system = (c b).system at he
  by_contra hn
  have h : Mixing.Disjoint (c a).system (c b).system := hd hn
  rw [← he] at h
  obtain ⟨A,ha,hA⟩ := event (spread a)
  apply not_self (c a).system ((c a).projection.preserves.measurable ha) _ h
  rw [(c a).projection.preserves.measureReal_preimage ha.nullMeasurableSet,hA]

end LightMixing.ThreeCut.Model
end
end
