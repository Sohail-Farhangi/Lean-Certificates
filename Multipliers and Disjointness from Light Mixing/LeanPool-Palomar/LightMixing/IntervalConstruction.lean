module

public import LightMixing.MildExample
public import LightMixing.NoFiniteExtension
public import LightMixing.ProperFactor
public import LightMixing.SupportFactors
public import LightMixing.ThreeIntervals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mixing.FMZDisintegration

@[expose] public section

/-! ## LightMixing.MildProduct -/

/-! # Ergodicity of the product of mildly mixing actions -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology
namespace LightMixing
variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
  {S : Mixing.System G X} {T : Mixing.System G Y}

theorem ergodic_of_one_limit (S : Mixing.System G X) {P : Set (Ultrafilter G)}
    (hm : S.IsUMixing P) {p : Ultrafilter G} (hp : p ∈ P) : S.IsErgodic := by
  intro A ha hi
  have ht := (S.isUMixing_iff_events P).mp hm p hp _ _ ha.compl ha
  have hz (g : G) : S.measure (Aᶜ ∩ S.act g ⁻¹' A) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [eventuallyEqSet_iff.mp (hi g)] with x hx h
    exact h.1 (hx.mp h.2)
  have he : S.measure.real Aᶜ * S.measure.real A = 0 := by
    refine tendsto_nhds_unique ht ?_
    simp only [Measure.real_def,hz,ENNReal.toReal_zero]
    exact tendsto_const_nhds
  rw [eventuallyEmptyOrUniv_iff]
  rcases mul_eq_zero.mp he with hu|hA
  · have h := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hu
    exact Or.inl (by simpa using measure_eq_zero_iff_ae_notMem.mp h)
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hA))

theorem product_umixing {P : Set (Ultrafilter G)} (hs : S.IsUMixing P) (ht : T.IsUMixing P) :
    (product_isJoining S T).system.IsUMixing P := by
  rw [Mixing.System.isUMixing_iff_events] at hs ht ⊢
  intro p hp
  apply mixing_on_pi_system _ _ _ generateFrom_prod.symm isPiSystem_prod
  rintro _ ⟨A,ha,B,hb,rfl⟩ _ ⟨C,hc,D,hd,rfl⟩
  have he (g) : (product_isJoining S T).system.measure
      ((A ×ˢ B) ∩ (product_isJoining S T).system.act g ⁻¹' (C ×ˢ D)) =
        S.measure (A ∩ S.act g ⁻¹' C) * T.measure (B ∩ T.act g ⁻¹' D) := by
    rw [← Measure.prod_prod]
    change S.measure.prod T.measure _ = _
    congr 1
    ext x
    exact and_and_and_comm
  simp only [Measure.real_def,he,ENNReal.toReal_mul]
  change Tendsto _ _ (𝓝 ((S.measure.prod T.measure (A ×ˢ B)).toReal *
    (S.measure.prod T.measure (C ×ˢ D)).toReal))
  rw [Measure.prod_prod,Measure.prod_prod,ENNReal.toReal_mul,ENNReal.toReal_mul,mul_mul_mul_comm]
  exact (hs p hp _ _ ha hc).mul (ht p hp _ _ hb hd)

theorem mild_product_ergodic [Countable G] [Infinite G]
    (hs : IsMildlyMixing S.koopmanZeroRep) (ht : IsMildlyMixing T.koopmanZeroRep) :
    (product_isJoining S T).system.IsErgodic := by
  let a := Infinite.natEmbedding G
  have ha := a.injective
  obtain ⟨p,hp,_⟩ := exists_freeIdempotent_fixed_of_rigidAlong S.koopmanZeroRep a
    (ha.tendsto_cofinite.mono_left atTop_le_cofinite) 0 (by intro y; simp)
  rw [isMildlyMixing_iff_isUMixing_freeIdempotents] at hs ht
  exact ergodic_of_one_limit _ (product_umixing (S := S) (T := T) hs ht) hp

end LightMixing
end
end

/-! ## LightMixing.MiddleDisjoint -/

/-! # Disjointness of finite extensions which remain mildly mixing -/

section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Topology Classical ProbabilityTheory
namespace LightMixing
variable {G X Y V W : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace V] [MeasurableSpace W] [StandardBorelSpace X] [StandardBorelSpace Y]
    [StandardBorelSpace V] [StandardBorelSpace W]
    {T : Mixing.System G X} {U : Mixing.System G Y} {S : Mixing.System G V} {R : Mixing.System G W}

theorem disjoint_finite_extensions [Countable G] [Infinite G]
    (F : FactorMap S T) (K : FactorMap R U)
    (hf : FiniteFibreModel S.measure F.toFun) (hk : FiniteFibreModel R.measure K.toFun)
    (hs : IsMildlyMixing S.koopmanZeroRep) (hr : IsMildlyMixing R.koopmanZeroRep)
    (hd : Mixing.Disjoint T U) : Mixing.Disjoint S R := by
  have : Nonempty V := ⟨(Eventually.exists (Eventually.of_forall (f := ae S.measure)
    (fun _ ↦ True.intro))).choose⟩
  have : Nonempty W := ⟨(Eventually.exists (Eventually.of_forall (f := ae R.measure)
    (fun _ ↦ True.intro))).choose⟩
  intro q hq
  have := hq.probability
  have hproj : MeasurePreserving (Prod.map F.toFun K.toFun) q (T.measure.prod U.measure) :=
    ⟨F.preserves.measurable.prodMap K.preserves.measurable,hd _ (hq.map F K)⟩
  have he : (F.conditionalKernel ∥ₖ K.conditionalKernel) ∘ₘ (T.measure.prod U.measure) =
      S.measure.prod R.measure := by
    rw [← F.comp_conditionalKernel,← K.comp_conditionalKernel,
      Measure.prod_comp_right,Measure.prod_comp_left, Measure.comp_assoc,
      Kernel.parallelComp_comp_parallelComp,Kernel.id_comp,Kernel.comp_id]
  have hatom := finite_extension_seen_atom F (finite_conditional_of_model F hf)
  have hatom' := finite_extension_seen_atom K (finite_conditional_of_model K hk)
  have hac : q ≪ S.measure.prod R.measure := by
    intro A hA
    have hnull : ∀ᵐ z ∂(F.conditionalKernel ∥ₖ K.conditionalKernel) ∘ₘ
        (T.measure.prod U.measure), z ∉ A := by
      rw [he]
      exact measure_eq_zero_iff_ae_notMem.mp hA
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hproj.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_comp hnull),
      hq.fst.quasiMeasurePreserving.ae hatom,hq.snd.quasiMeasurePreserving.ae hatom']
        with z hz h₁ h₂ hmem
    have hzero := measure_eq_zero_iff_ae_notMem.mpr hz
    rw [Kernel.parallelComp_apply] at hzero
    have hle : (F.conditionalKernel (F.toFun z.1)).prod
        (K.conditionalKernel (K.toFun z.2)) ({z.1} ×ˢ {z.2}) = 0 := by
      apply measure_mono_null _ hzero
      rintro w ⟨hw₁,hw₂⟩
      rwa [show w = z from Prod.ext hw₁ hw₂]
    rw [Measure.prod_prod] at hle
    exact mul_ne_zero h₁.ne' h₂.ne' hle
  have h := Mixing.System.eq_smul_of_invariant_absolutelyContinuous
    (mild_product_ergodic hs hr) q hq.invariant hac
  rw [measure_univ,one_smul] at h
  exact h

omit [StandardBorelSpace X] in
theorem SignCocycle.finite_model (c : SignCocycle T) :
    FiniteFibreModel c.system.measure c.projection.toFun := by
  refine ⟨univ,Eventually.of_forall fun _ ↦ trivial,fun x ↦ ?_⟩
  apply (finite_range (fun b : Bool ↦ (x,b))).subset
  rintro ⟨y,b⟩ ⟨_,h⟩
  exact ⟨b,Prod.ext (Eq.symm h) rfl⟩

theorem pairwise_middle [Countable G] [Infinite G] (c : SignCocycle T) (d : SignCocycle U)
    (hc : c.binary.OddMixing) (hd : d.binary.OddMixing)
    (ht : IsMildlyMixing T.koopmanZeroRep) (hu : IsMildlyMixing U.koopmanZeroRep)
    (h : Mixing.Disjoint T U) : Mixing.Disjoint c.system d.system :=
  disjoint_finite_extensions c.projection d.projection c.finite_model d.finite_model
    (c.binary.mild hc ht) (d.binary.mild hd hu) h

end LightMixing
end
end

/-! ## LightMixing.ThreeCutTable -/

/-! # Nine successive gaps distinguish the two spacer orders

The amount of spacer material preceding a given copy among the 27
copies three stages later is read from its three ternary digits.
All finite tables in this file are reduced by the kernel.
-/

section
namespace LightMixing.ThreeCut

def insertion (a : Bool) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then (if a then 0 else 1) else 1

def before (a b c : Bool) (r : ℕ) : ℕ :=
  insertion a (r % 3) + r / 3 + insertion b (r / 3 % 3) + r / 9 + insertion c (r / 9)

theorem increments (a b c : Bool) (r : ℕ) (hr : r < 26) :
    before a b c r ≤ before a b c (r+1) ∧ before a b c (r+1) ≤ before a b c r + 1 := by
  have h : ∀ x y z : Bool, ∀ i : Fin 26,
      before x y z i ≤ before x y z (i.val+1) ∧
      before x y z (i.val+1) ≤ before x y z i + 1 := by decide
  exact h a b c ⟨r,hr⟩

theorem before_le (a b c : Bool) {r j : ℕ} (hr : r + j ≤ 26) :
    before a b c r ≤ before a b c (r+j) ∧ before a b c (r+j) ≤ before a b c r + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h,k⟩ := ih (by omega)
    obtain ⟨u,v⟩ := increments a b c (r+j) (by omega)
    rw [← Nat.add_assoc]
    omega

def displacement (a b c : Bool) (r j : ℕ) := before a b c r + j - before a b c (r+j)

set_option maxHeartbeats 3000000 in
theorem different (a b c d f g : Bool) (ha : a ≠ d) (r s : Fin 18) :
    ∃ j : Fin 10, displacement a b c r j ≠ displacement d f g s j := by
  have h : ∀ b c f g : Bool, ∀ r s : Fin 18, ∃ j : Fin 10,
      displacement true b c r j ≠ displacement false f g s j := by decide
  cases a <;> cases d
  · contradiction
  · obtain ⟨j,hj⟩ := h f g b c s r
    exact ⟨j,hj.symm⟩
  · exact h b c f g r s
  · contradiction

end LightMixing.ThreeCut
end

/-! ## LightMixing.ThreeCutPlace -/

/-! # Locations of tower copies after three further cuts -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Classical
namespace LightMixing.ThreeCut
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
    {n r i j : ℕ}

def place (e : ℕ → Bool) (n r : ℕ) := r * height n + before (e n) (e (n+1)) (e (n+2)) r

def child (e : ℕ → Bool) (n j : ℕ) := j * height n + insertion (e n) j

theorem place_decomp (e : ℕ → Bool) (n r : ℕ) :
    place e n r = child e (n+2) (r/9) + child e (n+1) (r/3%3) + child e n (r%3) := by
  have hh : r * height n =
      (r/9*9 + r/3%3*3 + r%3) * height n := by congr 1; omega
  have hd : r/3 = r/9*3 + r/3%3 := by omega
  unfold place child before
  rw [hh,height_succ (n+1),height_succ n]
  simp only [add_mul,mul_add,mul_one,mul_assoc]
  ring_nf
  omega

theorem place_le (e : ℕ → Bool) (n : ℕ) (hr : r ≤ 26) (hi : i < height n) :
    place e n r + i < height (n+3) := by
  have hb := (before_le (e n) (e (n+1)) (e (n+2))
    (r := r) (j := 26-r) (by omega)).1
  rw [Nat.add_sub_of_le hr] at hb
  have htop : ∀ a b c : Bool, before a b c 26 = 13 := by decide
  rw [htop] at hb
  unfold place
  rw [height_succ (n+2),height_succ (n+1),height_succ n]
  have ht := Nat.mul_le_mul_right (height n) hr
  omega

theorem place_sep (e : ℕ → Bool) (n : ℕ) {s : ℕ} (h : r < s) (hs : s ≤ 26) (hi : i < height n) :
    place e n r + i < place e n s := by
  have hb := (before_le (e n) (e (n+1)) (e (n+2))
    (r := r) (j := s-r) (by omega)).1
  rw [Nat.add_sub_of_le h.le] at hb
  have ht := Nat.mul_le_mul_right (height n) (show r+1 ≤ s from h)
  rw [Nat.succ_mul] at ht
  unfold place
  omega

namespace Data
variable (d : Data S e)

theorem child_level (hj : j < 3) (hi : i < height n) :
    child e n j + i < height (n+1) ∧ d.L (n+1) (child e n j + i) ⊆ d.L n i := by
  have he := d.cut n i hi
  interval_cases j
  · simp only [child,insertion,ite_true,zero_mul,zero_add]
    exact ⟨hi.trans (height_mono (by omega)),d.first hi⟩
  · have h₁ : child e n 1 = offset e n := by simp [child,insertion,offset]
    rw [h₁]
    refine ⟨by have := offset_range e n; rw [height_succ]; omega,?_⟩
    rw [he]
    exact fun _ hx ↦ Or.inl (Or.inr hx)
  · have h₂ : child e n 2 = 2*height n + 1 := by simp [child,insertion]
    rw [h₂]
    refine ⟨by rw [height_succ]; omega,?_⟩
    rw [he]
    exact fun _ hx ↦ Or.inr hx

theorem place_level (hr : r ≤ 26) (hi : i < height n) :
    d.L (n+3) (place e n r + i) ⊆ d.L n i := by
  obtain ⟨h₀,s₀⟩ := d.child_level (j := r%3) (by omega) hi
  obtain ⟨h₁,s₁⟩ := d.child_level (j := r/3%3) (by omega) h₀
  obtain ⟨_,s₂⟩ := d.child_level (j := r/9) (by omega) h₁
  rw [place_decomp,add_assoc,add_assoc]
  exact s₂.trans (s₁.trans s₀)

end Data
end LightMixing.ThreeCut
end
end

/-! ## LightMixing.ThreeCutBlock -/

/-! # Truncated copies and the mass of their union -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Classical
namespace LightMixing.ThreeCut.Data
variable {X : Type*} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
    (d : Data S e) {n i : ℕ}

def block (n : ℕ) (r : Fin 18) := ⋃ i : Fin (height n - 9),
  d.L (n+3) (place e n r + i)

theorem block_meas (n : ℕ) (r : Fin 18) : MeasurableSet (d.block n r) :=
  MeasurableSet.iUnion fun _ ↦ d.meas _ _

theorem inside (n : ℕ) (r : Fin 18) (i : Fin (height n - 9)) :
    place e n r + i < height (n+3) :=
  place_le e n (by omega) (by omega)

theorem block_mass (n : ℕ) (r : Fin 18) :
    S.measure.real (d.block n r) = ((height n - 9 : ℕ) : ℝ) * S.measure.real (d.L (n+3) 0) := by
  unfold block
  rw [measureReal_iUnion_fintype]
  · simp_rw [fun i ↦ d.measure_level (inside (e := e) n r i)]
    simp
  · intro i j h
    exact d.disjoint _ _ _ (inside n r i) (inside n r j) (fun he ↦ h (Fin.ext (Nat.add_left_cancel he)))
  · exact fun _ ↦ d.meas _ _

theorem blocks_disjoint (n : ℕ) : Pairwise (Function.onFun _root_.Disjoint (d.block n)) := by
  suffices ∀ r s : Fin 18, r < s → _root_.Disjoint (d.block n r) (d.block n s) by
    intro r s h
    rcases lt_or_gt_of_ne h with hl|hl
    · exact this r s hl
    · exact (this s r hl).symm
  intro r s hrs
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  have h := place_sep e n (show r.val < s.val from hrs) (by omega)
    (show i.val < height n by omega)
  exact Set.disjoint_left.mp (d.disjoint _ _ _ (inside n r i) (inside n s j) (by omega)) hi hj

def window (n : ℕ) := ⋃ r : Fin 18, d.block n r

theorem window_meas (n : ℕ) : MeasurableSet (d.window n) :=
  MeasurableSet.iUnion (d.block_meas n)

theorem window_mass : Tendsto (fun n ↦ S.measure.real (d.window n)) atTop (𝓝 (2/3)) := by
  have ht : Tendsto (fun n ↦ S.measure.real (tower d.L n)) atTop (𝓝 (1:ℝ)) := by
    have hh := d.exhaust.const_sub 1
    simp only [probReal_compl_eq_one_sub (d.tower_meas _),sub_sub_cancel,sub_zero] at hh
    exact hh
  have hz := d.base_vanish.comp (tendsto_add_atTop_nat 3)
  have hs := (ht.const_mul (2/3)).sub (hz.const_mul 162)
  rw [mul_one,mul_zero,sub_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_ge_atTop 9] with n hn
  have h₁ : 9 ≤ height n := hn.trans (height_gt n).le
  simp only [Function.comp_apply,window,measureReal_iUnion_fintype (μ := S.measure) (d.blocks_disjoint n)
    (d.block_meas n),d.block_mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub h₁,d.mass]
  rw [d.level_step_mass n,d.level_step_mass (n+1),d.level_step_mass (n+2)]
  push_cast
  ring

end LightMixing.ThreeCut.Data
end
end

/-! ## LightMixing.ThreeCutJoint -/

/-! # Detecting two different powers in a joining of arbitrary standard spaces

This generalizes the real-coordinate argument for interval exchanges.
The two tower spaces may be different.
-/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff
namespace LightMixing.ThreeCut
open Exchange

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {S : Mixing.System Z X}
    {p : Ultrafilter ℕ} {c : ℝ}

def mismatch (S : Mixing.System Z X) (E : Set X) (m j : ℤ) (B : Set X) :=
  E ∩ ((S.act (time m) ⁻¹' B) ∆ (S.act (time j) ⁻¹' B))

theorem mismatch_meas {E B : Set X} (he : MeasurableSet E) (hb : MeasurableSet B)
    (m j : ℤ) : MeasurableSet (mismatch S E m j B) :=
  he.inter (((S.preserves _).measurable hb).symmDiff ((S.preserves _).measurable hb))

def Tests (S : Mixing.System Z X) (p : Ultrafilter ℕ) (E : ℕ → Set X)
    (m : ℕ → ℤ) (j : ℤ) : Prop :=
  ∀ B : Set X, MeasurableSet B →
    Tendsto (fun n ↦ S.measure.real (mismatch S (E n) (m n) j B)) (p : Filter ℕ) (𝓝 0)

variable {R : Mixing.System Z X} {V : Mixing.System Z Y} {μ : Measure (X × Y)}
    {F : ℕ → Set X} {G : ℕ → Set Y}

theorem fst_small (h : IsJoining R V μ) (hf : ∀ n, MeasurableSet (F n))
    (ht : Tendsto (fun n ↦ R.measure.real (F n)) (p : Filter ℕ) (𝓝 0)) :
    Tendsto (fun n ↦ μ.real (Prod.fst ⁻¹' F n)) (p : Filter ℕ) (𝓝 0) :=
  ht.congr (fun n ↦ (h.fst.measureReal_preimage (hf n).nullMeasurableSet).symm)

theorem snd_small (h : IsJoining R V μ) (hg : ∀ n, MeasurableSet (G n))
    (ht : Tendsto (fun n ↦ V.measure.real (G n)) (p : Filter ℕ) (𝓝 0)) :
    Tendsto (fun n ↦ μ.real (Prod.snd ⁻¹' G n)) (p : Filter ℕ) (𝓝 0) :=
  ht.congr (fun n ↦ (h.snd.measureReal_preimage (hg n).nullMeasurableSet).symm)

theorem stable_prod (h : IsJoining R V μ)
    (hf : ∀ n, MeasurableSet (F n)) (hg : ∀ n, MeasurableSet (G n))
    (hF : Stable R p F) (hG : Stable V p G) :
    Stable h.system p (fun n ↦ F n ×ˢ G n) := by
  have := h.probability
  have hl := fst_small h (fun n ↦ ((R.preserves _).measurable (hf n)).symmDiff (hf n)) hF
  have hr := snd_small h (fun n ↦ ((V.preserves _).measurable (hg n)).symmDiff (hg n)) hG
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ (small_union hl hr)
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change z ∈ ((R.prodAct V (time 1) ⁻¹' F n ×ˢ G n) ∆ (F n ×ˢ G n)) at hz
  simp only [Mixing.System.prodAct,Prod.map,mem_symmDiff,mem_union,mem_prod,mem_preimage] at *
  tauto

theorem extra_shift (h : IsJoining R V μ) (he : h.system.IsErgodic)
    (hf : ∀ n, MeasurableSet (F n)) (hg : ∀ n, MeasurableSet (G n))
    (hs : Stable h.system p (fun n ↦ F n ×ˢ G n))
    (hc : 0 < c)
    (ht : Tendsto (fun n ↦ μ.real (F n ×ˢ G n)) (p : Filter ℕ) (𝓝 c))
    {m : ℕ → ℤ} {i j : ℤ} (h₁ : Tests R p F m i) (h₂ : Tests V p G m j)
    {A : Set X} {B : Set Y} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    μ.real (A ×ˢ B) = μ.real ((R.act (time i) ⁻¹' A) ×ˢ (V.act (time j) ⁻¹' B)) := by
  have := h.probability
  let U (n : ℕ) := (F n ×ˢ G n) ∩ h.system.act (time (m n)) ⁻¹' (A ×ˢ B)
  let W := (R.act (time i) ⁻¹' A) ×ˢ (V.act (time j) ⁻¹' B)
  have hw : MeasurableSet W :=
    ((R.preserves _).measurable ha).prod ((V.preserves _).measurable hb)
  have hp (n : ℕ) := (hf n).prod (hg n)
  have hl := fst_small h (fun n ↦ mismatch_meas (hf n) ha _ _) (h₁ A ha)
  have hr := snd_small h (fun n ↦ mismatch_meas (hg n) hb _ _) (h₂ B hb)
  have hh : Tendsto (fun n ↦ μ.real (U n)) (p : Filter ℕ) (𝓝 (c*μ.real W)) := by
    refine tendsto_events
      (fun n ↦ (hp n).inter ((h.invariant _).measurable (ha.prod hb)))
      (fun n ↦ (hp n).inter hw) ?_ (small_union hl hr) (hs.original hp he ht hw)
    intro n z hz
    simp only [W,Mixing.System.prodAct,Prod.map,mem_symmDiff,mem_union,mem_prod,
      mem_inter_iff,mem_preimage,mismatch] at hz ⊢
    tauto
  exact mul_left_cancel₀ hc.ne' (tendsto_nhds_unique (hs.moved hp he m ht (ha.prod hb)) hh)

theorem pre_sum (R : Mixing.System Z X) (A : Set X) (k l : ℤ) :
    R.act (time l) ⁻¹' (R.act (time k) ⁻¹' A) = R.act (time (k+l)) ⁻¹' A := by
  ext x
  rw [mem_preimage,mem_preimage,mem_preimage,Tower.act_add]

theorem all_powers (B : Set Y) (k : ℤ)
    (h : ∀ A : Set X, MeasurableSet A →
      μ (A ×ˢ B) = μ ((R.act (time k) ⁻¹' A) ×ˢ B)) (n : ℤ)
    {A : Set X} (ha : MeasurableSet A) :
    μ ((R.act (time (k*n)) ⁻¹' A) ×ˢ B) = μ (A ×ˢ B) := by
  have hn (m : ℕ) (C : Set X) (hc : MeasurableSet C) :
      μ ((R.act (time (k*m)) ⁻¹' C) ×ˢ B) = μ (C ×ˢ B) := by
    induction m with
    | zero => simp only [Nat.cast_zero,mul_zero,show time 0 = 1 from rfl,R.act_one,preimage_id]
    | succ m ih =>
      rw [Nat.cast_succ,mul_add,mul_one,← pre_sum,← h _ ((R.preserves _).measurable hc),ih]
  rcases Int.eq_nat_or_neg n with ⟨m,rfl|rfl⟩
  · exact hn m _ ha
  rw [← hn m _ ((R.preserves _).measurable ha),pre_sum,mul_neg,neg_add_cancel,
    show time 0 = 1 from rfl,R.act_one,preimage_id]

theorem independent (h : IsJoining R V μ)
    (hm : IsMildlyMixing R.koopmanZeroRep)
    {i j : ℤ} (hij : i ≠ j)
    (hs : ∀ {A : Set X} {B : Set Y}, MeasurableSet A → MeasurableSet B →
      μ.real (A ×ˢ B) = μ.real ((R.act (time i) ⁻¹' A) ×ˢ (V.act (time j) ⁻¹' B))) :
    μ = R.measure.prod V.measure := by
  have := h.probability
  let k := i-j
  have hk : k ≠ 0 := sub_ne_zero.mpr hij
  apply Measure.ext_prod
  intro A B ha hb
  have hi (C : Set X) (hc : MeasurableSet C) :
      μ (C ×ˢ B) = μ ((R.act (time k) ⁻¹' C) ×ˢ B) := by
    have h₀ := (h.invariant (time j)).measureReal_preimage
      ((((R.preserves (time k)).measurable hc).prod hb).nullMeasurableSet)
    have h₁ : R.prodAct V (time j) ⁻¹' ((R.act (time k) ⁻¹' C) ×ˢ B) =
        (R.act (time i) ⁻¹' C) ×ˢ (V.act (time j) ⁻¹' B) := by
      ext z
      simp only [Mixing.System.prodAct,Prod.map,mem_preimage,mem_prod,← Tower.act_add,
        show k+j = i from sub_add_cancel _ _]
    rw [h₁] at h₀
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((hs hc hb).trans h₀)
  let D := (Prod.snd : X × Y → Y) ⁻¹' B
  let ν := (μ.restrict D).fst
  have hle : ν ≤ R.measure :=
    (Measure.fst_mono Measure.restrict_le_self).trans (show μ.fst = R.measure from h.fst.map_eq).le
  have hinv (g : Z) : MeasurePreserving ((power R k).act g) ν ν := by
    refine ⟨((power R k).preserves g).measurable,?_⟩
    apply Measure.ext
    intro C hc
    rw [Measure.map_apply ((power R k).preserves g).measurable hc]
    unfold ν
    rw [Measure.fst_apply (((power R k).preserves g).measurable hc),Measure.fst_apply hc,
      Measure.restrict_apply (measurable_fst (((power R k).preserves g).measurable hc)),
      Measure.restrict_apply (measurable_fst hc)]
    exact all_powers B k hi g.toAdd hc
  have he := Mixing.System.eq_smul_of_invariant_absolutelyContinuous
    (total hm hk) ν hinv (Measure.absolutelyContinuous_of_le hle)
  have hi' := congrArg (fun m : Measure X ↦ m A) he
  unfold ν at hi'
  rw [Measure.fst_apply ha,Measure.fst_univ,Measure.restrict_apply_univ,
    Measure.restrict_apply (measurable_fst ha),Measure.smul_apply,smul_eq_mul,mul_comm] at hi'
  rw [Measure.prod_prod,← h.snd.measure_preimage hb.nullMeasurableSet]
  exact hi'

end LightMixing.ThreeCut
end
end

/-! ## LightMixing.ThreeCutTests -/

/-! # A fixed displacement on a truncated copy -/

section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical symmDiff
namespace LightMixing.ThreeCut
open Exchange
variable {X : Type} [MeasurableSpace X] {S : Mixing.System Z X} {e : ℕ → Bool}
    {p : Ultrafilter ℕ} {n : ℕ} {B : Set X}

def testTime (j : Fin 10) (n : ℕ) : ℤ := ((j.val * (height n + 1) : ℕ) : ℤ)

def delta (e : ℕ → Bool) (n : ℕ) (r : Fin 18) (j : Fin 10) :=
  displacement (e n) (e (n+1)) (e (n+2)) r j

theorem delta_le (e : ℕ → Bool) (n : ℕ) (r : Fin 18) (j : Fin 10) :
    delta e n r j ≤ 9 := by
  have h := before_le (e n) (e (n+1)) (e (n+2))
    (r := r.val) (j := j.val) (by omega)
  unfold delta displacement
  omega

theorem place_shift (e : ℕ → Bool) (n : ℕ) (r : Fin 18) (j : Fin 10) (i : ℕ) :
    place e n r + i + j.val*(height n+1) = place e n (r.val+j.val) + (i + delta e n r j) := by
  have h := before_le (e n) (e (n+1)) (e (n+2))
    (r := r.val) (j := j.val) (by omega)
  unfold delta displacement place
  rw [mul_add,mul_one,add_mul]
  omega

namespace Data
variable (d : Data S e)

theorem block_move (r : Fin 18) (j : Fin 10) (ub : uniform d.L n B) {x : X}
    (hx : x ∈ d.block n r) :
    S.act (time (testTime j n)) x ∈ B ↔ move S (delta e n r j) x ∈ B := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have h := delta_le e n r j
  have h₀ : i.val + delta e n r j < height n := by omega
  have h₁ : place e n r + i + j.val*(height n+1) < height (n+3) := by
    rw [place_shift]
    exact place_le e n (by omega) h₀
  have h₂ := d.shifted h₁ hi
  rw [place_shift] at h₂
  exact ub _ h₀ _ (d.place_level (by omega) h₀ h₂) _
    (d.shifted h₀ (d.place_level (by omega) (by omega) hi))

theorem block_tests (hp : (p : Filter ℕ) ≤ atTop)
    (r : Fin 18) (j : Fin 10) {k : ℕ} (hk : ∀ᶠ n in (p : Filter ℕ), delta e n r j = k) :
    Tests S p (fun n ↦ d.block n r) (testTime j) (k : ℤ) := by
  intro A ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hk,(d.approximate A ha (ε/2) (by positivity)).filter_mono hp]
    with n hn h
  obtain ⟨B,hb,ub,hB⟩ := h
  have hs : mismatch S (d.block n r) (testTime j n) k A ⊆
      (S.act (time (testTime j n)) ⁻¹' (A ∆ B)) ∪ (S.act (time k) ⁻¹' (A ∆ B)) := by
    rintro x ⟨hx,hx'⟩
    have he := d.block_move r j ub hx
    rw [hn] at he
    change S.act (time (testTime j n)) x ∈ B ↔ S.act (time k) x ∈ B at he
    simp only [mem_symmDiff,mem_preimage,mem_union] at hx' ⊢
    tauto
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  refine (measureReal_mono hs).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  rw [(S.preserves _).measureReal_preimage (ha.symmDiff hb).nullMeasurableSet,
    (S.preserves _).measureReal_preimage (ha.symmDiff hb).nullMeasurableSet]
  linarith

theorem block_stable (hp : (p : Filter ℕ) ≤ atTop) (r : Fin 18) :
    Stable S p (fun n ↦ d.block n r) := by
  have ht : Tendsto (fun n ↦ 2 * S.measure.real (d.L (n+3) 0)) (p : Filter ℕ) (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((d.base_vanish.comp (tendsto_add_atTop_nat 3)).mono_left hp).const_mul 2
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ ht
  intro n
  let A := d.block n r
  have ha : MeasurableSet A := d.block_meas n r
  have hb := (S.preserves (time 1)).measurable ha
  have h : A \ (S.act (time 1) ⁻¹' A) ⊆ d.L (n+3) (place e n r + (height n - 10)) := by
    rintro x ⟨hx,hh⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases htop : i.val = height n - 10
    · rwa [← htop]
    exfalso
    apply hh
    let j : Fin (height n - 9) := ⟨i.val+1,by omega⟩
    refine mem_iUnion.mpr ⟨j,?_⟩
    have hu := inside (e := e) n r j
    change place e n r + (i.val+1) < _ at hu
    rw [← add_assoc] at hu
    change move S 1 x ∈ d.L _ (place e n r + (i.val+1))
    rw [← add_assoc]
    exact d.shifted hu hi
  have hz := measureReal_mono (μ := S.measure) h
  rw [d.measure_level (place_le e n (by omega : r.val ≤ 26) (i := height n - 10)
    (by have := height_pos n; omega))] at hz
  have hs := measureReal_inter_add_sdiff (μ := S.measure) (s := S.act (time 1) ⁻¹' A) ha
  rw [inter_comm,(S.preserves _).measureReal_preimage ha.nullMeasurableSet] at hs
  rw [measureReal_symmDiff_eq hb ha]
  dsimp only [A] at *
  linarith [measureReal_inter_add_sdiff (μ := S.measure) (s := d.block n r) hb]

end Data
end LightMixing.ThreeCut
end
end

/-! ## LightMixing.ThreeCutDisjoint -/

/-! # Disjointness when the spacer positions disagree infinitely often -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Topology Classical
namespace LightMixing.ThreeCut
open Exchange

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {S : Mixing.System Z X}
    {T : Mixing.System Z Y} {e f : ℕ → Bool} {p : Ultrafilter ℕ} {μ : Measure (X × Y)}
    (d : Data S e) (t : Data T f)

theorem paired_block (h : IsJoining S T μ) {n : ℕ}
    (hl : 3/5 < S.measure.real (d.window n)) (hr : 3/5 < T.measure.real (t.window n)) :
    ∃ r s : Fin 18, 1/2000 ≤ μ.real (d.block n r ×ˢ t.block n s) := by
  have := h.probability
  let P (i : Fin 18 × Fin 18) := d.block n i.1 ×ˢ t.block n i.2
  have hh := Data.whole_le μ (Prod.fst ⁻¹' d.window n) (Prod.snd ⁻¹' t.window n)
  rw [h.fst.measureReal_preimage (d.window_meas n).nullMeasurableSet,
    probReal_compl_eq_one_sub (measurable_snd (t.window_meas n)),
    h.snd.measureReal_preimage (t.window_meas n).nullMeasurableSet] at hh
  have hs : (Prod.fst ⁻¹' d.window n) ∩ (Prod.snd ⁻¹' t.window n) ⊆ ⋃ i ∈ Finset.univ, P i := by
    rintro z ⟨hx,hy⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion₂.mpr ⟨(i,j),Finset.mem_univ _,hi,hj⟩
  have hsum := (measureReal_mono (μ := μ) hs (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le (μ := μ) _ _)
  by_contra! hn
  have hsmall : ∑ i, μ.real (P i) ≤ ∑ _i : Fin 18 × Fin 18, (1/2000:ℝ) :=
    Finset.sum_le_sum fun i _ ↦ (hn i.1 i.2).le
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul] at hsmall
  norm_num at hsmall
  linarith

theorem positive_block (hp : (p : Filter ℕ) ≤ atTop)
    (h : IsJoining S T μ) (he : h.system.IsErgodic) :
    ∃ r s : Fin 18, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n ↦ μ.real (d.block n r ×ˢ t.block n s)) (p : Filter ℕ) (𝓝 c) := by
  have := h.probability
  have hu : ∀ᶠ n in (p : Filter ℕ), ∃ r s : Fin 18,
      1/2000 ≤ μ.real (d.block n r ×ˢ t.block n s) := by
    apply Eventually.filter_mono hp
    have hx : (3:ℝ)/5 < 2/3 := by norm_num
    filter_upwards [d.window_mass.eventually (lt_mem_nhds hx),
      t.window_mass.eventually (lt_mem_nhds hx)] with n hl hr
    exact paired_block d t h hl hr
  obtain ⟨r,h₁⟩ := Ultrafilter.eventually_exists_iff.mp hu
  obtain ⟨s,h₂⟩ := Ultrafilter.eventually_exists_iff.mp h₁
  have hf n := d.block_meas n r
  have hg n := t.block_meas n s
  have hs := stable_prod h hf hg (d.block_stable hp r) (t.block_stable hp s)
  obtain ⟨c,_,hc⟩ := weak_events p (generator_ergodic he)
    (fun n ↦ d.block n r ×ˢ t.block n s) (fun n ↦ (hf n).prod (hg n)) hs
  have ht := hc univ MeasurableSet.univ
  simp only [inter_univ,probReal_univ,mul_one] at ht
  exact ⟨r,s,c,lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2000) (ge_of_tendsto ht h₂),ht⟩

theorem displacement_pair (hp : ∀ᶠ n in (p : Filter ℕ), e n ≠ f n) (r s : Fin 18) :
    ∃ j : Fin 10, ∃ k l : ℕ, k ≠ l ∧
      (∀ᶠ n in (p : Filter ℕ), delta e n r j = k) ∧
      (∀ᶠ n in (p : Filter ℕ), delta f n s j = l) := by
  have hh : ∀ᶠ n in (p : Filter ℕ), ∃ j : Fin 10, delta e n r j ≠ delta f n s j := by
    filter_upwards [hp] with n hn
    exact different (e n) (e (n+1)) (e (n+2)) (f n) (f (n+1)) (f (n+2)) hn r s
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hh
  have hi (a : ℕ → Bool) (u : Fin 18) :
      ∃ k : Fin 10, ∀ᶠ n in (p : Filter ℕ), delta a n u j = k.val := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall fun n ↦ ⟨⟨_,Nat.lt_succ_of_le (delta_le a n u j)⟩,rfl⟩
  obtain ⟨k,hk⟩ := hi e r
  obtain ⟨l,hl⟩ := hi f s
  refine ⟨j,k,l,?_,hk,hl⟩
  obtain ⟨m,h₁,h₂,h₃⟩ := (hj.and (hk.and hl)).exists
  rwa [← h₂,← h₃]

local instance : Countable Z := Multiplicative.toAdd.injective.countable
variable [StandardBorelSpace X] [StandardBorelSpace Y]
include d t

theorem Data.disjoint_of_different (hcode : ∃ᶠ n in atTop, e n ≠ f n) :
    Mixing.Disjoint S T := by
  have : Nonempty X := ⟨(Eventually.exists (Eventually.of_forall (f := ae S.measure)
    (fun _ ↦ True.intro))).choose⟩
  have : Nonempty Y := ⟨(Eventually.exists (Eventually.of_forall (f := ae T.measure)
    (fun _ ↦ True.intro))).choose⟩
  let L := atTop ⊓ Filter.principal {n | e n ≠ f n}
  have : L.NeBot := frequently_iff_neBot.mp hcode
  let p := Ultrafilter.of L
  have hp : (p : Filter ℕ) ≤ atTop := (Ultrafilter.of_le L).trans inf_le_left
  have hd : ∀ᶠ n in (p : Filter ℕ), e n ≠ f n :=
    le_principal_iff.mp ((Ultrafilter.of_le L).trans inf_le_right)
  apply disjoint_of_ergodic_joinings (mild_ergodic d.mild) (mild_ergodic t.mild)
  intro μ h he
  obtain ⟨r,s,c,hc,ht⟩ := positive_block d t hp h he
  obtain ⟨j,k,l,hne,hk,hl⟩ := displacement_pair hd r s
  have hf n := d.block_meas n r
  have hg n := t.block_meas n s
  have hs := stable_prod h hf hg (d.block_stable hp r) (t.block_stable hp s)
  apply independent h d.mild (show (k:ℤ) ≠ l by omega)
  exact fun ha hb ↦ extra_shift h he hf hg hs hc ht
    (d.block_tests hp r j hk) (t.block_tests hp s j hl) ha hb

end LightMixing.ThreeCut
end
end

/-! ## LightMixing.ThreeCutIndex -/

/-! # A concrete realization of each spacer code

The geometric index of a level is its position among the equal
subintervals of the unit interval, read from left to right.
The dynamical index reads the stacked levels from bottom to top.
-/

section
namespace LightMixing.ThreeCut.Model
open Data
variable {e : ℕ → Bool} {n i j k : ℕ}

def slot (e : ℕ → Bool) (n : ℕ) :=
  if e n then 2 * height n else height n

def index (e : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, k =>
    if k < height n then 3 * index e n k
    else if k = slot e n then 3 * height n
    else if k < 2 * height n + 1 then 3 * index e n (k - offset e n) + 1
    else 3 * index e n (k - (2 * height n + 1)) + 2

theorem locate (e : ℕ → Bool) (n : ℕ) (hk : k < height (n+1)) :
    k = slot e n ∨ ∃ j < 3, ∃ i < height n, k = child e n j + i := by
  by_cases hs : k = slot e n
  · exact .inl hs
  right
  rw [height_succ] at hk
  by_cases h₀ : k < height n
  · exact ⟨0,by decide,k,h₀,by simp [child,insertion]⟩
  by_cases h₂ : 2*height n + 1 ≤ k
  · exact ⟨2,by decide,k-(2*height n+1),by omega,by simp [child,insertion]; omega⟩
  refine ⟨1,by decide,k - offset e n,?_,?_⟩ <;>
    cases h : e n <;> simp [slot,offset,child,insertion,h] at * <;> omega

theorem child_index (e : ℕ → Bool) (hj : j < 3) (hi : i < height n) :
    index e (n+1) (child e n j + i) = 3 * index e n i + j := by
  interval_cases j <;> cases h : e n <;>
    simp [index,child,offset,slot,insertion,h,hi] <;> split_ifs <;>
      omega

theorem spacer_index (e : ℕ → Bool) (n : ℕ) :
    index e (n+1) (slot e n) = 3 * height n := by
  have h : ¬ slot e n < height n := by unfold slot; split <;> omega
  simp [index,h]

theorem index_lt (e : ℕ → Bool) (hi : i < height n) : index e n i < height n := by
  induction n generalizing i with
  | zero => simp [index,height]
  | succ n ih =>
    rcases locate e n hi with rfl | ⟨j,hj,k,hk,rfl⟩
    · rw [spacer_index,height_succ]; omega
    rw [child_index _ hj hk,height_succ]
    have := ih hk
    omega

theorem inj (e : ℕ → Bool) (hi : i < height n) (hk : k < height n)
    (h : index e n i = index e n k) : i = k := by
  induction n generalizing i k with
  | zero => simp only [height] at hi hk; omega
  | succ n ih =>
    rcases locate e n hi with rfl | ⟨j,hj,a,ha,rfl⟩ <;>
      rcases locate e n hk with rfl | ⟨l,hl,b,hb,rfl⟩
    · rfl
    · rw [spacer_index,child_index _ hl hb] at h
      have := index_lt e hb
      omega
    · rw [spacer_index,child_index _ hj ha] at h
      have := index_lt e ha
      omega
    · rw [child_index _ hl hb,child_index _ hj ha] at h
      rw [show j = l by omega,ih ha hb (by omega)]

theorem surj (e : ℕ → Bool) (hk : k < height n) :
    ∃ i < height n, index e n i = k := by
  let f : Fin (height n) → Fin (height n) := fun i ↦ ⟨_,index_lt e i.isLt⟩
  have hf : Function.Injective f := fun i j h ↦ Fin.ext
    (inj e i.isLt j.isLt (congrArg Fin.val h))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hf ⟨k,hk⟩
  exact ⟨i,i.isLt,congrArg Fin.val hi⟩

end LightMixing.ThreeCut.Model
end

/-! ## LightMixing.ThreeCutLevels -/

/-! # The equal-length levels in the interval model -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal
namespace LightMixing.ThreeCut.Model
variable {n i j k : ℕ} {x : ℝ}

def width (n : ℕ) : ℝ := 2/3 * (1/3 : ℝ)^n

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  unfold width
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3)
      (by norm_num : (1:ℝ)/3 < 1)).const_mul (2/3)

theorem width_step (n : ℕ) : width n = 3 * width (n+1) := by
  unfold width
  rw [pow_succ]
  ring

theorem right_end (n : ℕ) : (height n : ℝ) * width n = 1 - width n / 2 := by
  induction n with
  | zero => norm_num [height,width]
  | succ n ih =>
    rw [width_step n] at ih
    rw [height_succ]
    push_cast
    linarith

def left (e : ℕ → Bool) (n i : ℕ) := (index e n i : ℝ) * width n

theorem rat_left (e : ℕ → Bool) (n i : ℕ) : ∃ q : ℚ, (q:ℝ) = left e n i :=
  ⟨(index e n i : ℚ) * (2/3 * (1/3 : ℚ)^n),by simp [left,width]⟩

theorem ends (e : ℕ → Bool) (n : ℕ) :
    left e n 0 = 0 ∧ left e n (height n - 1) + width n = 2/3 := by
  induction n with
  | zero => norm_num [left,index,width]
  | succ n ih =>
    have hp := height_pos n
    have h₀ := child_index e (n := n) (j := 0) (by decide) hp
    simp only [child,insertion,ite_true,zero_mul,add_zero] at h₀
    have h₂ := child_index e (j := 2) (by decide) (show height n - 1 < height n by omega)
    rw [show child e n 2 + (height n - 1) = height (n+1) - 1 by
      simp [child,insertion,height_succ]; omega] at h₂
    unfold left at *
    rw [h₀,h₂]
    rw [width_step n] at ih
    push_cast
    constructor <;> linarith

def clean := (Set.range ((↑) : ℚ → ℝ))ᶜ

theorem clean_meas : MeasurableSet clean := (Set.countable_range _).measurableSet.compl

theorem clean_add (hx : x ∈ clean) {a : ℝ} (ha : ∃ q : ℚ, (q:ℝ) = a) : x + a ∈ clean := by
  obtain ⟨q,rfl⟩ := ha
  rintro ⟨r,hr⟩
  exact hx ⟨r-q,by rw [Rat.cast_sub,hr]; abel⟩

def domain : Set ℝ := Ico 0 1 ∩ clean

def level (e : ℕ → Bool) (n i : ℕ) : Set ℝ :=
  Ico (left e n i) (left e n i + width n) ∩ clean

theorem level_meas (e : ℕ → Bool) (n i : ℕ) : MeasurableSet (level e n i) :=
  measurableSet_Ico.inter clean_meas

theorem level_sub (e : ℕ → Bool) (hi : i < height n) : level e n i ⊆ domain := by
  have h : (index e n i : ℝ) + 1 ≤ height n := by exact_mod_cast Nat.succ_le_of_lt (index_lt e hi)
  have hh := mul_le_mul_of_nonneg_right h (width_pos n).le
  rw [add_mul,one_mul,right_end] at hh
  rintro x ⟨⟨hx,hx'⟩,hc⟩
  unfold left at hx hx'
  exact ⟨⟨le_trans (by have := width_pos n; positivity) hx,by linarith [width_pos n]⟩,hc⟩

theorem separated (e : ℕ → Bool) (hi : i < height n) (hj : j < height n) (hne : i ≠ j) :
    _root_.Disjoint (level e n i) (level e n j) := by
  have hs (a b : ℕ) (h : index e n a < index e n b) :
      left e n a + width n ≤ left e n b := by
    have hh : (index e n a : ℝ) + 1 ≤ index e n b := by exact_mod_cast Nat.succ_le_of_lt h
    simpa only [add_mul,one_mul,left] using mul_le_mul_of_nonneg_right hh (width_pos n).le
  apply Set.disjoint_left.mpr
  rintro x ⟨⟨hx,hx'⟩,_⟩ ⟨⟨hy,hy'⟩,_⟩
  rcases lt_or_gt_of_ne (mt (inj e hi hj) hne) with h|h
  · linarith [hs _ _ h]
  · linarith [hs _ _ h]

end LightMixing.ThreeCut.Model
end
end

/-! ## LightMixing.ThreeCutInterval -/

/-! # Refinement and exhaustion of the interval model -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace LightMixing.ThreeCut.Model
variable {n i j k : ℕ} {x : ℝ}

theorem graded (e : ℕ → Bool) (hj : j < 3) (hi : i < height n) :
    left e (n+1) (child e n j + i) = left e n i + j * width (n+1) := by
  unfold left
  rw [child_index _ hj hi,width_step n]
  push_cast
  ring

theorem refine_level (e : ℕ → Bool) (hi : i < height n) :
    level e n i = level e (n+1) (child e n 0 + i) ∪ level e (n+1) (child e n 1 + i) ∪
      level e (n+1) (child e n 2 + i) := by
  ext x
  simp only [level,graded e (by decide : 0 < 3) hi,graded e (by decide : 1 < 3) hi,
    graded e (by decide : 2 < 3) hi,mem_union,mem_inter_iff,mem_Ico,width_step n]
  push_cast
  constructor
  · rintro ⟨⟨h₁,h₂⟩,hc⟩
    rcases lt_or_ge x (left e n i + width (n+1)) with h|h
    · exact .inl (.inl ⟨⟨by linarith,by linarith⟩,hc⟩)
    rcases lt_or_ge x (left e n i + 2 * width (n+1)) with ht|ht
    · exact .inl (.inr ⟨⟨by linarith,by linarith⟩,hc⟩)
    · exact .inr ⟨⟨ht,by linarith⟩,hc⟩
  · have := width_pos (n+1)
    rintro ((⟨⟨h₁,h₂⟩,hc⟩ | ⟨⟨h₁,h₂⟩,hc⟩) | ⟨⟨h₁,h₂⟩,hc⟩) <;>
      exact ⟨⟨by linarith,by linarith⟩,hc⟩

theorem covering (e : ℕ → Bool) (hx : x ∈ domain) (h : x < 1 - width n / 2) :
    ∃ i < height n, x ∈ level e n i := by
  rw [← right_end] at h
  have h₀ : 0 ≤ x / width n := div_nonneg hx.1.1 (width_pos n).le
  have h₁ := (le_div_iff₀ (width_pos n)).mp (Nat.floor_le h₀)
  have h₂ := (div_lt_iff₀ (width_pos n)).mp (Nat.lt_floor_add_one (x / width n))
  have h₃ : (⌊x / width n⌋₊ : ℝ) < height n :=
    lt_of_mul_lt_mul_right (h₁.trans_lt h) (width_pos n).le
  obtain ⟨i,hi,he⟩ := surj e (show ⌊x / width n⌋₊ < height n by exact_mod_cast h₃)
  refine ⟨i,hi,⟨?_,?_⟩,hx.2⟩ <;> unfold left <;> rw [he]
  · exact h₁
  · simpa only [add_mul,one_mul] using h₂

theorem interior (e : ℕ → Bool) (hx : x ∈ domain) :
    ∀ᶠ n in atTop, ∃ i, 0 < i ∧ i+1 < height n ∧ x ∈ level e n i := by
  have hx₀ : 0 < x := lt_of_le_of_ne hx.1.1 (fun h ↦ hx.2 ⟨0,by simpa using h⟩)
  have hx₁ := sub_pos.mpr hx.1.2
  have hx₂ : 0 < |x - 2/3| :=
    abs_pos.mpr (sub_ne_zero.mpr (fun h ↦ hx.2 ⟨2/3,by push_cast; exact h.symm⟩))
  filter_upwards [width_zero.eventually (gt_mem_nhds hx₀),width_zero.eventually (gt_mem_nhds hx₁),
    width_zero.eventually (gt_mem_nhds hx₂)] with n h₀ h₁ h₂
  obtain ⟨i,hi,hi'⟩ := covering e hx (n := n) (by linarith [width_pos n])
  have ha := hi'.1.1
  have hb := hi'.1.2
  obtain ⟨he₀,he₁⟩ := ends e n
  refine ⟨i,?_,?_,hi'⟩
  · by_contra! hn
    rw [show i = 0 by omega] at hb
    linarith
  · by_contra! hn
    rw [show i = height n - 1 by omega] at ha hb
    rcases lt_abs.mp h₂ with h|h <;> linarith

end LightMixing.ThreeCut.Model
end
end

/-! ## LightMixing.ThreeCutAdjacent -/

/-! # Consistency of successive stack translations -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace LightMixing.ThreeCut.Model
variable {e : ℕ → Bool} {m n i j k : ℕ} {x y z : ℝ}

def shift (e : ℕ → Bool) (n i j : ℕ) := left e n j - left e n i

theorem rational_shift (e : ℕ → Bool) (n i j : ℕ) : ∃ q : ℚ, (q:ℝ) = shift e n i j := by
  obtain ⟨a,ha⟩ := rat_left e n i
  obtain ⟨b,hb⟩ := rat_left e n j
  exact ⟨b-a,by rw [Rat.cast_sub,hb,ha]; rfl⟩

theorem translate (j : ℕ) (hx : x ∈ level e n i) :
    x + shift e n i j ∈ level e n j := by
  refine ⟨?_,clean_add hx.2 (rational_shift e n i j)⟩
  have ha := hx.1.1
  have hb := hx.1.2
  unfold shift
  constructor <;> linarith

def Adjacent (e : ℕ → Bool) (n : ℕ) (x y : ℝ) :=
  ∃ i, i+1 < height n ∧ x ∈ level e n i ∧ y = x + shift e n i (i+1)

theorem Adjacent.advance (h : Adjacent e n x y) : Adjacent e (n+1) x y := by
  obtain ⟨i,hi,hx,rfl⟩ := h
  have hi' : i < height n := by omega
  rw [refine_level e hi'] at hx
  have step (j : ℕ) (hj : j < 3) (h : x ∈ level e (n+1) (child e n j + i)) :
      Adjacent e (n+1) x (x + shift e n i (i+1)) := by
    refine ⟨child e n j + i,?_,h,?_⟩
    · rw [height_succ]
      interval_cases j <;> simp [child,insertion] <;> first | omega | split <;> omega
    · unfold shift
      rw [add_assoc (child e n j) i 1,graded e hj hi,graded e hj hi']
      ring
  rcases hx with (hx|hx)|hx
  · exact step 0 (by decide) hx
  · exact step 1 (by decide) hx
  · exact step 2 (by decide) hx

theorem Adjacent.up (h : Adjacent e n x y) (hn : n ≤ m) : Adjacent e m x y := by
  induction m,hn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.advance

theorem Adjacent.right (h : Adjacent e n x y) (h' : Adjacent e m x z) : y = z := by
  obtain ⟨i,hi,hx,hy⟩ := h.up (le_max_left n m)
  obtain ⟨j,hj,hx',hz⟩ := h'.up (le_max_right n m)
  have hij : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (separated e (n := max n m) (by omega) (by omega) hn) hx hx'
  rwa [hy,hij,eq_comm]

theorem Adjacent.left (h : Adjacent e n x z) (h' : Adjacent e m y z) : x = y := by
  obtain ⟨i,hi,hx,hz⟩ := h.up (le_max_left n m)
  obtain ⟨j,hj,hy,hz'⟩ := h'.up (le_max_right n m)
  have h₁ : z ∈ level e (max n m) (i+1) := hz.symm ▸ translate (i+1) hx
  have h₂ : z ∈ level e (max n m) (j+1) := hz'.symm ▸ translate (j+1) hy
  have hij : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (separated e hi hj (by omega)) h₁ h₂
  rw [hij] at hz
  exact add_right_cancel (hz.symm.trans hz')

theorem Adjacent.in_domain (h : Adjacent e n x y) : x ∈ domain ∧ y ∈ domain := by
  obtain ⟨i,hi,hx,rfl⟩ := h
  exact ⟨level_sub e (by omega : i < height n) hx,level_sub e hi (translate _ hx)⟩

end LightMixing.ThreeCut.Model
end
end

/-! ## LightMixing.ThreeCutSuccessor -/

/-! # The successor bijection -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace LightMixing.ThreeCut.Model
variable {e : ℕ → Bool} {m n i j k : ℕ} {x y z : ℝ}

def Next (e : ℕ → Bool) (x y : ℝ) :=
  (∃ n, Adjacent e n x y) ∨ (x ∉ domain ∧ y = x)

theorem Next.right (h : Next e x y) (h' : Next e x z) : y = z := by
  rcases h with ⟨n,h⟩ | ⟨ha,rfl⟩ <;> rcases h' with ⟨m,h'⟩ | ⟨hb,rfl⟩
  · exact h.right h'
  · exact (hb h.in_domain.1).elim
  · exact (ha h'.in_domain.1).elim
  · rfl

theorem Next.left (h : Next e x z) (h' : Next e y z) : x = y := by
  rcases h with ⟨n,h⟩ | ⟨ha,rfl⟩ <;> rcases h' with ⟨m,h'⟩ | ⟨hb,rfl⟩
  · exact h.left h'
  · exact (hb h.in_domain.2).elim
  · exact (ha h'.in_domain.2).elim
  · rfl

theorem next_exists (e : ℕ → Bool) (x : ℝ) : ∃ y, Next e x y := by
  by_cases hx : x ∈ domain
  · obtain ⟨n,i,_,hi,h⟩ := (interior e hx).exists
    exact ⟨_,.inl ⟨n,i,hi,h,rfl⟩⟩
  · exact ⟨x,.inr ⟨hx,rfl⟩⟩

theorem prev_exists (e : ℕ → Bool) (y : ℝ) : ∃ x, Next e x y := by
  by_cases hy : y ∈ domain
  · obtain ⟨n,i,hip,hi,h⟩ := (interior e hy).exists
    refine ⟨_,.inl ⟨n,i-1,by omega,translate (i-1) h,?_⟩⟩
    rw [Nat.sub_add_cancel hip]
    unfold shift
    ring
  · exact ⟨y,.inr ⟨hy,rfl⟩⟩

def succ (e : ℕ → Bool) : ℝ ≃ ℝ where
  toFun x := (next_exists e x).choose
  invFun y := (prev_exists e y).choose
  left_inv x := (prev_exists e _).choose_spec.left (next_exists e x).choose_spec
  right_inv y := (next_exists e _).choose_spec.right (prev_exists e y).choose_spec

theorem succ_spec (e : ℕ → Bool) (x : ℝ) : Next e x (succ e x) :=
  (next_exists e x).choose_spec

theorem succ_step (hi : i+1 < height n) (hx : x ∈ level e n i) :
    succ e x = x + shift e n i (i+1) :=
  (succ_spec e x).right (.inl ⟨n,i,hi,hx,rfl⟩)

theorem succ_image (e : ℕ → Bool) (hi : i+1 < height n) :
    succ e ⁻¹' level e n (i+1) = level e n i := by
  ext x
  constructor
  · intro h
    have hh := translate i (show succ e x ∈ level e n (i+1) from h)
    have ha : Next e (succ e x + shift e n (i+1) i) (succ e x) :=
      .inl ⟨n,i,hi,hh,by unfold shift; ring⟩
    rwa [(succ_spec e x).left ha]
  · intro hx
    rw [mem_preimage,succ_step hi hx]
    exact translate _ hx

theorem succ_domain (e : ℕ → Bool) : succ e ⁻¹' Ico 0 1 = Ico 0 1 := by
  ext x
  rw [mem_preimage]
  rcases succ_spec e x with ⟨_,h⟩|⟨_,h⟩
  · exact iff_of_true h.in_domain.2.1 h.in_domain.1.1
  · rw [h]

theorem succ_rat (e : ℕ → Bool) (x : ℝ) : ∃ q : ℚ, succ e x = x + q := by
  rcases succ_spec e x with ⟨n,i,hi,hx,h⟩|⟨_,h⟩
  · obtain ⟨q,hq⟩ := rational_shift e n i (i+1)
    exact ⟨q,by rw [hq,h]⟩
  · exact ⟨0,by simp [h]⟩

end LightMixing.ThreeCut.Model
end
end

/-! ## LightMixing.ThreeCutMeasure -/

/-! # The cut-and-stack transformation preserves Lebesgue measure -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace LightMixing.ThreeCut.Model

theorem succ_meas (e : ℕ → Bool) : Measurable (succ e) := by
  intro A ha
  have hu : succ e ⁻¹' A = (domainᶜ ∩ A) ∪
      ⋃ n : ℕ, ⋃ i : ℕ, ⋃ _ : i+1 < height n,
        level e n i ∩ (fun x ↦ x + shift e n i (i+1)) ⁻¹' A := by
    ext x
    constructor
    · intro hx
      rw [mem_preimage] at hx
      rcases succ_spec e x with ⟨n,i,hi,h,h'⟩|⟨h,h'⟩
      · rw [h'] at hx
        exact .inr (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,h,hx⟩⟩⟩)
      · rw [h'] at hx
        exact .inl ⟨h,hx⟩
    · rintro (⟨hx,h⟩|h)
      · rwa [mem_preimage,(succ_spec e x).right (.inr ⟨hx,rfl⟩)]
      · obtain ⟨n,h⟩ := mem_iUnion.mp h
        obtain ⟨i,h⟩ := mem_iUnion.mp h
        obtain ⟨hi,hx,h⟩ := mem_iUnion.mp h
        rw [mem_preimage,succ_step hi hx]
        exact h
  rw [hu]
  exact (((measurableSet_Ico.inter clean_meas).compl).inter ha).union
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      (level_meas _ _ _).inter ((measurable_id.add measurable_const) ha))

theorem piecewise_translation (f : ℝ ≃ ℝ) (hm : Measurable f)
    (h : ∀ x : ℝ, ∃ q : ℚ, f x = x + q) : MeasurePreserving f volume volume := by
  refine ⟨hm,?_⟩
  apply Measure.ext
  intro A ha
  rw [Measure.map_apply hm ha]
  let B (q : ℚ) := {x : ℝ | f x = x + q} ∩ f ⁻¹' A
  let C (q : ℚ) := (fun y : ℝ ↦ y + -(q:ℝ)) ⁻¹' B q
  have hb (q) : MeasurableSet (B q) :=
    (measurableSet_eq_fun hm (measurable_id.add measurable_const)).inter (hm ha)
  have hc (q) : MeasurableSet (C q) := (measurable_id.add measurable_const) (hb q)
  have db : Pairwise (Function.onFun _root_.Disjoint B) := by
    intro q r hne
    apply Set.disjoint_left.mpr
    intro x hq hr
    exact hne (Rat.cast_injective (add_left_cancel (hq.1.symm.trans hr.1)))
  have he (q : ℚ) (y : ℝ) (hy : y ∈ C q) : f (y + -(q:ℝ)) = y :=
    Eq.trans hy.1 (show y + -(q:ℝ) + q = y by ring)
  have dc : Pairwise (Function.onFun _root_.Disjoint C) := by
    intro q r hne
    apply Set.disjoint_left.mpr
    intro y hq hr
    have h₀ := f.injective ((he q y hq).trans (he r y hr).symm)
    exact hne (Rat.cast_injective (neg_injective (add_left_cancel h₀)))
  have hu : f ⁻¹' A = ⋃ q, B q := by
    ext x
    obtain ⟨q,hq⟩ := h x
    exact ⟨fun hx ↦ mem_iUnion.mpr ⟨q,hq,hx⟩,fun hx ↦ (mem_iUnion.mp hx).choose_spec.2⟩
  have hv : A = ⋃ q, C q := by
    ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    constructor
    · intro hx
      obtain ⟨q,hq⟩ := h x
      refine mem_iUnion.mpr ⟨q,?_⟩
      change f x + -(q:ℝ) ∈ B q
      rw [show f x + -(q:ℝ) = x by rw [hq]; abel]
      exact ⟨hq,hx⟩
    · intro hx
      obtain ⟨q,hq⟩ := mem_iUnion.mp hx
      exact (he q (f x) hq) ▸ (show f (f x + -(q:ℝ)) ∈ A from hq.2)
  rw [hu,hv,measure_iUnion db hb,measure_iUnion dc hc]
  exact tsum_congr fun q ↦ (measure_preimage_add_right volume (-(q:ℝ)) (B q)).symm

def law : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure law where
  measure_univ := by rw [law,Measure.restrict_apply_univ,Real.volume_Ico]; simp

theorem succ_preserves (e : ℕ → Bool) : MeasurePreserving (succ e) law law := by
  have hp := (piecewise_translation (succ e) (succ_meas e) (succ_rat e)).restrict_preimage
    (measurableSet_Ico (a := 0) (b := 1))
  rw [succ_domain] at hp
  exact hp

end LightMixing.ThreeCut.Model
end
end

/-! ## LightMixing.ThreeCutAction -/

/-! # The integer action on the interval -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace LightMixing.ThreeCut.Model

def perm (e : ℕ → Bool) : Equiv.Perm ℝ := succ e

theorem perm_inv (e : ℕ → Bool) : MeasurePreserving ⇑((perm e)⁻¹) law law := by
  have hm : Measurable ((succ e).symm) := by
    apply ((succ_meas e).measurableEmbedding (succ e).injective).measurable_comp_iff.mp
    simp [measurable_id]
  let F : ℝ ≃ᵐ ℝ := ⟨succ e,succ_meas e,hm⟩
  exact MeasurePreserving.symm F (succ_preserves e)

theorem powers_preserve (e : ℕ → Bool) (k : ℤ) : MeasurePreserving (perm e ^ k) law law := by
  rcases Int.eq_nat_or_neg k with ⟨m,rfl|rfl⟩
  · rw [zpow_natCast,Equiv.Perm.coe_pow]
    exact (succ_preserves e).iterate m
  · rw [zpow_neg,zpow_natCast,← _root_.inv_pow,Equiv.Perm.coe_pow]
    exact (perm_inv e).iterate m

def system (e : ℕ → Bool) : Mixing.System Z ℝ where
  measure := law
  probability := inferInstance
  act g := ⇑(perm e ^ g.toAdd)
  act_one := by change ⇑(perm e ^ (0:ℤ)) = _; rw [zpow_zero]; rfl
  act_mul g h := by
    change ⇑(perm e ^ (g.toAdd + h.toAdd)) = _
    rw [zpow_add]
    rfl
  preserves g := powers_preserve e g.toAdd

theorem system_step (e : ℕ → Bool) : move (system e) 1 = succ e := by
  change ⇑(perm e ^ ((1:ℕ):ℤ)) = _
  rw [Nat.cast_one,zpow_one]
  rfl

theorem stack (e : ℕ → Bool) (n i k : ℕ) (hi : i+k < height n) :
    move (system e) k ⁻¹' level e n (i+k) = level e n i := by
  induction k with
  | zero => rw [move_zero,preimage_id,Nat.add_zero]
  | succ k ih =>
    have he : move (system e) (k+1) = (succ e) ∘ move (system e) k := by
      ext x
      rw [add_comm,move_add,system_step]
      rfl
    rw [he,preimage_comp,← Nat.add_assoc,succ_image e (by omega)]
    exact ih (by omega)

end LightMixing.ThreeCut.Model
end
end

/-! ## LightMixing.ThreeCutModel -/

/-! # Exhaustion and approximation for the interval towers -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ENNReal symmDiff
namespace LightMixing.ThreeCut.Model

theorem level_measure (e : ℕ → Bool) {n i : ℕ} (hi : i < height n) :
    law.real (level e n i) = width n := by
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ clean :=
    measure_eq_zero_iff_ae_notMem.mp ((Set.countable_range ((↑) : ℚ → ℝ)).measure_zero _)
  have he : level e n i =ᵐ[volume] Ico (left e n i) (left e n i + width n) := by
    filter_upwards [h] with x hx
    exact propext (and_iff_left hx)
  have hs : level e n i ⊆ Ico 0 1 := (level_sub e hi).trans inter_subset_left
  rw [Measure.real_def,law,Measure.restrict_apply (level_meas _ _ _),
    inter_eq_self_of_subset_left hs,measure_congr he,Real.volume_Ico,add_sub_cancel_left,
    ENNReal.toReal_ofReal (width_pos n).le]

theorem exhaustion (e : ℕ → Bool) :
    Tendsto (fun n ↦ law.real (tower (level e) n)ᶜ) atTop (𝓝 0) := by
  have ht := width_zero.div_const 2
  rw [zero_div] at ht
  apply ht.congr
  intro n
  have hm : MeasurableSet (tower (level e) n) := MeasurableSet.iUnion (fun _ ↦ level_meas _ _ _)
  rw [probReal_compl_eq_one_sub hm,tower,measureReal_iUnion_fintype]
  · simp_rw [fun i : Fin (height n) ↦ level_measure e i.isLt]
    simp [right_end]
  · exact fun i j h ↦ separated e i.isLt j.isLt (mt Fin.ext h)
  · exact fun _ ↦ level_meas _ _ _

def enlarge (e : ℕ → Bool) (n : ℕ) (K : Set ℝ) :=
  K ∪ ⋃ i : Fin (height n), ⋃ _ : (K ∩ level e n i).Nonempty, level e n i

theorem enlarge_meas (e : ℕ → Bool) (n : ℕ) {K : Set ℝ} (hk : MeasurableSet K) :
    MeasurableSet (enlarge e n K) :=
  hk.union (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ level_meas _ _ _)

theorem enlarge_uniform (e : ℕ → Bool) (n : ℕ) (K : Set ℝ) : uniform (level e) n (enlarge e n K) := by
  intro i hi x hx y hy
  have h (z : ℝ) (hz : z ∈ level e n i) :
      z ∈ enlarge e n K ↔ (K ∩ level e n i).Nonempty := by
    constructor
    · rintro (h|h)
      · exact ⟨z,h,hz⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      obtain ⟨hK,hj⟩ := mem_iUnion.mp hj
      have he : i = j.val := by
        by_contra hn
        exact Set.disjoint_left.mp (separated e hi j.isLt hn) hz hj
      rwa [he]
    · intro h
      exact .inr (mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨h,hz⟩⟩)
  exact (h x hx).trans (h y hy).symm

theorem approximation (e : ℕ → Bool) (A : Set ℝ) (ha : MeasurableSet A) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ E : Set ℝ, MeasurableSet E ∧ uniform (level e) n E ∧ law.real (A ∆ E) < ε := by
  have hd := ENNReal.ofReal_pos.mpr (half_pos he)
  obtain ⟨K,hk,hK,h₁⟩ := ha.exists_isCompact_sdiff_lt (measure_ne_top law _) hd.ne'
  obtain ⟨U,hu,hU,_,h₂⟩ := ha.exists_isOpen_sdiff_lt (measure_ne_top law _) hd.ne'
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_thickening_subset_open hU (hk.trans hu)
  filter_upwards [width_zero.eventually (gt_mem_nhds hδ)] with n hn
  refine ⟨_,enlarge_meas e n hK.measurableSet,enlarge_uniform e n K,?_⟩
  have hs : enlarge e n K ⊆ U := by
    rintro x (hx|hx)
    · exact hu (hk hx)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨⟨y,hy,hy'⟩,hx'⟩ := mem_iUnion.mp hi
    apply hsub
    refine Metric.mem_thickening_iff.mpr ⟨y,hy,?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hy'.1.1,hy'.1.2,hx'.1.1,hx'.1.2]
  have ht : A ∆ enlarge e n K ⊆ (A \ K) ∪ (U \ A) := by
    rintro x (⟨hx,hx'⟩|⟨hx,hx'⟩)
    · exact .inl ⟨hx,fun h ↦ hx' (.inl h)⟩
    · exact .inr ⟨hs hx,hx'⟩
  refine (measureReal_mono ht).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  have hr {D : Set ℝ} (hD : law D < ENNReal.ofReal (ε/2)) : law.real D < ε/2 := by
    simpa only [Measure.real_def,ENNReal.toReal_ofReal (half_pos he).le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top law D) ENNReal.ofReal_ne_top).mpr hD
  linarith [hr h₁,hr h₂]

end LightMixing.ThreeCut.Model
end
end

/-! ## LightMixing.ThreeCutContinuum -/

/-! # A continuum of pairwise disjoint three-cut maps and their middle extensions -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
open scoped Classical Topology
namespace LightMixing.ThreeCut.Model

local instance : Countable Z := Multiplicative.toAdd.injective.countable

def data (e : ℕ → Bool) : Data (system e) e where
  L := level e
  meas := level_meas e
  disjoint := fun _ _ _ ↦ separated e
  shift := stack e
  cut n i hi := by
    simpa [child,insertion] using refine_level e hi
  exhaust := exhaustion e
  approximate := approximation e

theorem event (e : ℕ → Bool) :
    ∃ A, MeasurableSet A ∧ (system e).measure.real A = 2/9 := by
  refine ⟨level e 1 0,level_meas _ _ _,?_⟩
  change law.real (level e 1 0) = _
  rw [level_measure _ (height_pos 1)]
  norm_num [width]

theorem not_light (e : ℕ → Bool) : ¬ (system e).IsLightlyMixing := by
  intro hl
  have h := (system e).trivialSupport_iff_light.mpr hl
  obtain ⟨A,ha,hA⟩ := event e
  have hs := (data e).full (data e).free
  have hm : MeasurableSet[(system e).supportSigma (freeUltrafilters Z)] A := by
    rw [show (system e).supportSigma _ = _ from hs]
    exact ha
  rcases h A hm with h₀ | h₀
  · rw [measureReal_def,h₀] at hA
    norm_num at hA
  · have hc := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr h₀
    rw [probReal_compl_eq_one_sub ha,hA] at hc
    norm_num at hc

def spread (a : ℕ → Bool) (n : ℕ) := a (Nat.unpair n).1

theorem differs {a b : ℕ → Bool} (h : a ≠ b) : ∃ᶠ n in atTop, spread a n ≠ spread b n := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine frequently_atTop.2 fun n ↦ ⟨Nat.pair i n,Nat.right_le_pair _ _,?_⟩
  simpa only [spread,Nat.unpair_pair] using hi

theorem continuum_bases : Pairwise fun a b ↦
    Mixing.Disjoint (system (spread a)) (system (spread b)) :=
  fun _ _ h ↦ (data _).disjoint_of_different (data _) (differs h)

theorem not_self {X : Type} [MeasurableSpace X] (S : Mixing.System Z X)
    {A : Set X} (ha : MeasurableSet A) (hA : S.measure.real A = 2/9) : ¬ Mixing.Disjoint S S := by
  intro h
  have he := h _ (S.graph_joining 1)
  have hh := congrArg (fun q : Measure (X × X) ↦ q.real (A ×ˢ A)) he
  have ht : (fun x ↦ (x,S.act 1 x)) ⁻¹' (A ×ˢ A) = A := by ext x; simp [S.act_one]
  change (S.measure.map (fun x ↦ (x,S.act 1 x))).real _ = (S.measure.prod S.measure).real _ at hh
  rw [Measure.real_def,Measure.map_apply (show Measurable (fun x ↦ (x,S.act 1 x)) from measurable_id.prodMk (S.preserves _).measurable)
    (ha.prod ha),ht,Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul] at hh
  change S.measure.real A = S.measure.real A * S.measure.real A at hh
  rw [hA] at hh
  norm_num at hh

def Middle {S : Mixing.System Z ℝ} (c : SignCocycle S) : Prop :=
  c.binary.OddMixing ∧ IsMildlyMixing c.system.koopmanZeroRep ∧
  (∃ b : SignCocycle c.system, IsMildlyMixing b.system.koopmanZeroRep ∧
    b.system.IsSupportGenerated (freeUltrafilters Z)) ∧
  c.system.InSupportClosure (freeUltrafilters Z) ∧
  ¬ c.system.IsSupportGenerated (freeUltrafilters Z) ∧
  (∀ A, MeasurableSet A → (MeasurableSet[c.system.supportSigma (freeUltrafilters Z)] A ↔
    ∃ B : Set ℝ, MeasurableSet B ∧ A =ᵐ[c.system.measure] Prod.fst ⁻¹' B)) ∧
  FiniteRectangleLimit c.system limit (fun _ : Bool × Bool ↦ 1/4)
    (fun i ↦ c.binary.quarter (Multiplicative.ofAdd (1 : ℤ)) i)

theorem extensions (e : ℕ → Bool) : ∃ c : SignCocycle (system e), Middle c := by
  obtain ⟨_,_,c,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := (data e).theorem5_2
  exact ⟨c,h₁,h₂,⟨b,h₃,h₄⟩,h₅,h₆,h₇,h₈⟩

theorem theorem5_2_continuum :
    ∃ c : (a : ℕ → Bool) → SignCocycle (system (spread a)),
      (∀ a, Middle (c a)) ∧ Function.Injective (fun a ↦ (c a).system) ∧
      Pairwise fun a b ↦ Mixing.Disjoint (c a).system (c b).system := by
  choose c hc using fun a ↦ extensions (spread a)
  have hd : Pairwise fun a b ↦ Mixing.Disjoint (c a).system (c b).system :=
    fun a b h ↦ pairwise_middle _ _ (hc a).1 (hc b).1 (data _).mild (data _).mild (continuum_bases h)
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
