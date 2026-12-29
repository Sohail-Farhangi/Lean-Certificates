module

public import LightMixing.Covers
public import LightMixing.SupportFactors
public import LightMixing.TwoPointExtensions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Instances.ZMod
public import Mixing.FMZRepresentations

@[expose] public section

/-! ## LightMixing.ExamplesBinary -/

/-! # The middle system in the binary-extension construction

An odd subspace with mixing coefficients forces every escaping weak limit
to take values on the base. The calculation applies to any binary skew
product whose sheet flip commutes with the action. -/

section
noncomputable section

namespace LightMixing

open Mixing MeasureTheory MeasurableSpace Filter Set
open scoped Topology

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
    {S : Mixing.System G (X × Bool)} {T : Mixing.System G X}

/-- The factor and the commuting fibre involution. -/
structure BinaryData (S : Mixing.System G (X × Bool)) (T : Mixing.System G X) where
  base : FactorMap S T
  proj : base.toFun = Prod.fst
  flip : FactorMap S S
  swap : flip.toFun = fun z ↦ (z.1,!z.2)

namespace BinaryData

variable (D : BinaryData S T)

/-- Decay on the odd subspace in the coefficient formulation. -/
def OddMixing : Prop :=
  ∀ v : Lp ℂ 2 S.measure, D.flip.pullback v = -v →
    ∀ w : Lp ℂ 2 S.measure,
      Tendsto (fun g ↦ inner ℂ w (S.koopmanRep g v)) cofinite (𝓝 0)

theorem flip_twice (v : Lp ℂ 2 S.measure) :
    D.flip.pullback (D.flip.pullback v) = v := by
  apply Lp.ext
  have hc (u : Lp ℂ 2 S.measure) :
      D.flip.pullback u =ᵐ[S.measure] u ∘ D.flip.toFun :=
    Lp.coeFn_compMeasurePreserving u D.flip.preserves
  refine (hc _).trans ((D.flip.preserves.quasiMeasurePreserving.ae_eq_comp (hc v)).trans ?_)
  simp [D.swap, Function.comp_def]

theorem limit_flip (h : D.OddMixing) {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (v : Lp ℂ 2 S.measure) :
    ultrafilterOperator S.koopmanRep p (D.flip.pullback v) =
      ultrafilterOperator S.koopmanRep p v := by
  have hneg : D.flip.pullback (v - D.flip.pullback v) = -(v - D.flip.pullback v) := by
    rw [map_sub, D.flip_twice, neg_sub]
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply ext_inner_left ℂ
  intro w
  rw [inner_zero_right]
  exact tendsto_nhds_unique (tendsto_ultrafilterOperator_coeff S.koopmanRep p w _)
    ((h _ hneg w).mono_left hp)

theorem eventLimit_flip (h : D.OddMixing) {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (A : Set (X × Bool)) (hA : MeasurableSet A) :
    S.eventLimit p hA ∘ D.flip.toFun =ᵐ[S.measure] S.eventLimit p hA := by
  have hc : D.flip.pullback (ultrafilterOperator S.koopmanRep p (eventVector S hA)) =
      ultrafilterOperator S.koopmanRep p (eventVector S hA) :=
    (D.flip.intertwines_pullback.ultrafilter p _).trans (D.limit_flip h hp _)
  have he := Lp.coeFn_compMeasurePreserving
    (ultrafilterOperator S.koopmanRep p (eventVector S hA)) D.flip.preserves
  change D.flip.pullback _ =ᵐ[S.measure] _ at he
  rw [hc] at he
  filter_upwards [he] with z hz using congrArg Complex.re hz.symm

/-- The support factor is precisely the base modulo null sets. -/
theorem support_iff (h : D.OddMixing) (hg : T.IsSupportGenerated (freeUltrafilters G))
    {A : Set (X × Bool)} (hA : MeasurableSet A) :
    MeasurableSet[S.supportSigma (freeUltrafilters G)] A ↔
      ∃ B : Set X, MeasurableSet B ∧ A =ᵐ[S.measure] Prod.fst ⁻¹' B := by
  constructor
  · intro ha
    have hinv := supportSigma_fixed_by (T := S) _ D.flip.toFun D.flip.preserves
      (fun _ hp ↦ D.eventLimit_flip h hp) A ha
    refine ⟨(fun x ↦ (x,false)) ⁻¹' A,
      (measurable_id.prodMk measurable_const) hA,?_⟩
    rw [eventuallyEqSet_iff]
    filter_upwards [hinv] with z hz
    rw [D.swap] at hz
    rcases z with ⟨x,b⟩
    cases b
    · rfl
    · exact hz.symm
  · rintro ⟨B,hB,he⟩
    have hm := D.base.measurable_of_supportGenerated hg hB
    rw [D.proj] at hm
    exact S.supportSigma_measurableSet_of_ae_eq _ hA hm he

theorem not_generated (h : D.OddMixing) :
    ¬ S.IsSupportGenerated (freeUltrafilters G) := by
  intro he
  have hm : MeasurableSet[S.supportSigma (freeUltrafilters G)]
      {z : X × Bool | z.2 = true} := by
    rw [show S.supportSigma _ = _ from he]
    exact measurable_snd (measurableSet_singleton true)
  have hinv := supportSigma_fixed_by (T := S) _ D.flip.toFun D.flip.preserves
    (fun _ hp ↦ D.eventLimit_flip h hp) _ hm
  obtain ⟨⟨x,b⟩,hx⟩ := hinv.exists
  rw [D.swap] at hx
  cases b <;> simp at hx

end BinaryData

end LightMixing
end
end

/-! ## LightMixing.ExamplesBinaryOps -/

/-! # Even and odd Koopman components of a binary extension -/

section
noncomputable section

namespace LightMixing.BinaryData

open Mixing MeasureTheory Filter Set
open scoped Topology

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]
    {S : Mixing.System G (X × Bool)} {T : Mixing.System G X}
    (D : BinaryData S T)

/-- Twice the even part is a pullback from the base. -/
theorem even_pullback (v : Lp ℂ 2 S.measure) :
    ∃ u : Lp ℂ 2 T.measure, D.base.pullback u = v + D.flip.pullback v := by
  let g : X → ℂ := fun x ↦ v (x,false) + v (x,true)
  have hg : Measurable g := by
    have hv : Measurable v := (Lp.stronglyMeasurable v).measurable
    exact (hv.comp (measurable_id.prodMk measurable_const)).add
      (hv.comp (measurable_id.prodMk measurable_const))
  have he : (v + D.flip.pullback v : Lp ℂ 2 S.measure) =ᵐ[S.measure] g ∘ D.base.toFun := by
    have hc : D.flip.pullback v =ᵐ[S.measure] v ∘ D.flip.toFun :=
      Lp.coeFn_compMeasurePreserving v D.flip.preserves
    filter_upwards [Lp.coeFn_add v (D.flip.pullback v),hc] with z hz hz'
    rw [hz,Pi.add_apply,hz',D.swap,D.proj]
    rcases z with ⟨x,b⟩
    cases b
    · rfl
    · exact add_comm _ _
  have hm : MemLp g 2 T.measure := by
    rw [← D.base.preserves.map_eq,memLp_map_measure_iff hg.aestronglyMeasurable
      D.base.preserves.measurable.aemeasurable]
    exact (Lp.memLp _).ae_eq he
  refine ⟨hm.toLp g, ?_⟩
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ D.base.preserves).trans
    ((D.base.preserves.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp).trans he.symm)

/-- The identity twice P(v) = π*(P₀(u)), where π*(u) = v + Rv. -/
theorem twice_limit (h : D.OddMixing) {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (v : Lp ℂ 2 S.measure) (u : Lp ℂ 2 T.measure)
    (he : D.base.pullback u = v + D.flip.pullback v) :
    (2:ℝ) • ultrafilterOperator S.koopmanRep p v =
      D.base.pullback (ultrafilterOperator T.koopmanRep p u) := by
  have hc : D.base.pullback (ultrafilterOperator T.koopmanRep p u) =
      ultrafilterOperator S.koopmanRep p (D.base.pullback u) :=
    D.base.intertwines_pullback.ultrafilter p u
  rw [hc,he,map_add,D.limit_flip h hp,two_smul]

/-- The weak limit Q=(I+U)(I+R)/4 on the binary extension. -/
theorem quarter_limit (h : D.OddMixing) {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (a : G) (hbase : ∀ u, ultrafilterOperator T.koopmanRep p u =
      (1/2:ℝ) • (u + T.koopmanRep a u)) (v : Lp ℂ 2 S.measure) :
    ultrafilterOperator S.koopmanRep p v =
      (1/4:ℝ) • ((v + D.flip.pullback v) + S.koopmanRep a (v + D.flip.pullback v)) := by
  obtain ⟨u,hu⟩ := D.even_pullback v
  have he := D.twice_limit h hp v u hu
  have hsm (w : Lp ℂ 2 T.measure) :
      D.base.pullback ((1/2:ℝ) • w) = (1/2:ℝ) • D.base.pullback w :=
    D.base.pullback.toContinuousLinearMap.map_smul_of_tower _ _
  rw [hbase,hsm,map_add,D.base.pullback_koopman,hu] at he
  have h' := congrArg (fun x : Lp ℂ 2 S.measure ↦ (1/2:ℝ) • x) he
  simpa only [smul_smul,show (1/2:ℝ)*2=1 by norm_num, one_smul,
    show (1/2:ℝ)*(1/2)=1/4 by norm_num] using h'

theorem mild [Countable G] (h : D.OddMixing) (hm : IsMildlyMixing T.koopmanZeroRep) :
    IsMildlyMixing S.koopmanZeroRep := by
  rw [isMildlyMixing_iff_isUMixing_freeIdempotents] at hm ⊢
  intro p hp
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,hu⟩ := D.even_pullback v
  have hu₀ : u ∈ meanZero T.measure := by
    rw [meanZero,Submodule.mem_orthogonal_singleton_iff_inner_right,
      ← D.base.pullback.inner_map_map,D.base.pullback_one,hu,inner_add_right]
    have h₁ : inner ℂ (constantOne S.measure) (v : Lp ℂ 2 S.measure) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
    rw [h₁,zero_add,← D.flip.pullback_one,D.flip.pullback.inner_map_map,h₁]
  have hT : Intertwines T.koopmanZeroRep T.koopmanRep (meanZero T.measure).subtypeL :=
    fun _ _ ↦ rfl
  have hS : Intertwines S.koopmanZeroRep S.koopmanRep (meanZero S.measure).subtypeL :=
    fun _ _ ↦ rfl
  have hu' : ultrafilterOperator T.koopmanRep p u = 0 := by
    have hh := (hT.ultrafilter p ⟨u,hu₀⟩).symm
    rw [hm p hp,zero_apply,map_zero] at hh
    exact hh
  have hv := D.twice_limit h hp.1 v u hu
  rw [hu',map_zero] at hv
  apply Subtype.ext
  exact (hS.ultrafilter p v).trans ((smul_eq_zero.mp hv).resolve_left (by norm_num))

end LightMixing.BinaryData
end
end

/-! ## LightMixing.RankFieldBase -/

/-! # The ordinary q-adic odometer for a labelled finite field -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits

/-- A field and an arbitrary labelling of ordinary q-ary digits. -/
structure Alphabet where
  q : ℕ
  two : 1 < q
  F : Type
  fieldF : Field F
  label : Fin q ≃ F

attribute [instance] Alphabet.fieldF

instance (r : Alphabet) : Fintype r.F := Fintype.ofEquiv _ r.label
instance (r : Alphabet) : MeasurableSpace r.F := ⊤
instance (r : Alphabet) : MeasurableSingletonClass r.F := ⟨fun _ ↦ trivial⟩

variable (r : Alphabet)

def base (r : Alphabet) (_ : ℕ) : ℕ := r.q

theorem one_lt_base (n : ℕ) : 1 < base r n := r.two

instance (n : ℕ) : NeZero (base r n) := ⟨(zero_lt_one.trans (one_lt_base r n)).ne'⟩

def size (r : Alphabet) : ℕ → ℕ
  | 0 => 1
  | n+1 => size r n * base r n

theorem size_eq_pow (n : ℕ) : size r n = r.q ^ n := by
  induction n with
  | zero => simp [size]
  | succ n ih => rw [size,ih,pow_succ]; rfl

theorem size_pos (n : ℕ) : 0 < size r n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (zero_lt_one.trans (one_lt_base r n))

instance (n : ℕ) : NeZero (size r n) := ⟨(size_pos r n).ne'⟩

theorem size_strict : StrictMono (size r) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [size]
  exact lt_mul_of_one_lt_right (size_pos _ _) (one_lt_base _ _)

theorem size_dvd {m n : ℕ} (h : m ≤ n) : size r m ∣ size r n := by
  induction h with
  | refl => exact dvd_refl _
  | step h ih => rw [size]; exact dvd_mul_of_dvd_left ih _

abbrev Columns (r : Alphabet) := (n : ℕ) → ZMod (size r n)

def raw (r : Alphabet) : ℤ →+ Columns r where
  toFun m n := m
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def group (r : Alphabet) : AddSubgroup (Columns r) :=
  (raw r).range.topologicalClosure

abbrev K (r : Alphabet) := ↥(group r)

instance : CompactSpace (K r) :=
  isCompact_iff_compactSpace.mp (AddSubgroup.isClosed_topologicalClosure (raw r).range).isCompact

def embed (r : Alphabet) : ℤ →+ K r :=
  (raw r).codRestrict (group r) fun z ↦ (raw r).range.le_topologicalClosure ⟨z,rfl⟩

def res {r : Alphabet} (x : K r) (n : ℕ) : ℕ := (x.val n).val

variable {r}

theorem res_lt (x : K r) (n : ℕ) : res x n < size r n := ZMod.val_lt _

theorem res_mod (x : K r) {m n : ℕ} (h : m ≤ n) : res x n % size r m = res x m := by
  let A := {z : Columns r | (z n).val % size r m = (z m).val}
  have hc : IsClosed A := by
    apply isClosed_eq
    · exact (continuous_of_discreteTopology (f := fun v : ZMod (size r n) ↦ v.val % size r m)).comp
        (continuous_apply n)
    · exact (continuous_of_discreteTopology (f := fun v : ZMod (size r m) ↦ v.val)).comp
        (continuous_apply m)
  have hi : ((raw r).range : Set (Columns r)) ⊆ A := by
    rintro z ⟨a,rfl⟩
    change (a : ZMod (size r n)).val % size r m = (a : ZMod (size r m)).val
    apply (Int.natCast_inj).mp
    rw [Int.natCast_emod,ZMod.val_intCast,ZMod.val_intCast,
      Int.emod_emod_of_dvd _ (Int.ofNat_dvd.mpr (size_dvd r h))]
  exact closure_minimal hi hc x.property

theorem res_shift (x : K r) (a : ℤ) (n : ℕ) :
    (res (embed r a + x) n : ℤ) = (a + res x n) % size r n := by
  rw [← ZMod.val_intCast]
  change (((a : ZMod (size r n)) + x.val n).val : ℤ) = _
  simp [res]

theorem res_cont (r : Alphabet) (n : ℕ) : Continuous (fun x : K r ↦ res x n) :=
  (continuous_of_discreteTopology (f := fun v : ZMod (size r n) ↦ v.val)).comp
    ((continuous_apply n).comp continuous_subtype_val)

theorem res_meas (r : Alphabet) (n : ℕ) : Measurable (fun x : K r ↦ res x n) :=
  (measurable_of_countable (fun v : ZMod (size r n) ↦ v.val)).comp
    ((measurable_pi_apply n).comp measurable_subtype_coe)

theorem res_ext {x y : K r} (h : ∀ n, res x n = res y n) : x = y :=
  Subtype.ext (funext fun n ↦ ZMod.val_injective _ (h n))

theorem embed_injective (r : Alphabet) : Function.Injective (embed r) := by
  intro a b h
  obtain ⟨n,hn⟩ := ((size_strict r).tendsto_atTop.eventually (eventually_gt_atTop (b-a).natAbs)).exists
  have he : (a : ZMod (size r n)) = (b : ZMod (size r n)) := congrArg (fun z ↦ z.val n) h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hd'
  by_contra hab
  exact (not_le.mpr hn) (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))) hd')

end LightMixing.FieldDigits
end
end

/-! ## LightMixing.RankFieldCarry -/

/-! # Carry termination for the ordinary q-adic odometer -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits

variable {r : Alphabet} {x y : K r} {m n : ℕ} {a : ℤ}

theorem res_mono (x : K r) (h : m ≤ n) : res x m ≤ res x n := by
  rw [← res_mod x h]
  exact Nat.mod_le _ _

theorem res_pred (h : m ≤ n) (he : res x n = res y n) : res x m = res y m := by
  rw [← res_mod x h,← res_mod y h,he]

theorem shift_res_pred (a : ℤ) (he : res x n = res y n) :
    res (embed r a + x) n = res (embed r a + y) n := by
  apply Int.natCast_inj.mp
  rw [res_shift,res_shift,he]

def digit (x : K r) (n : ℕ) : Fin (base r n) :=
  ⟨res x (n+1) / size r n, by
    rw [Nat.div_lt_iff_lt_mul (size_pos _ _),mul_comm]
    exact res_lt x (n+1)⟩

theorem digit_eq (x : K r) (n : ℕ) :
    res x (n+1) = res x n + size r n * (digit x n).val := by
  rw [← res_mod x (Nat.le_succ n)]
  exact (Nat.mod_add_div _ _).symm

theorem digit_pred (h : m < n) (he : res x n = res y n) : digit x m = digit y m := by
  apply Fin.ext
  exact congrArg (fun z ↦ z / size r m) (res_pred h he)

/-- No carry leaves the first n digits when adding a. -/
def Stops (a : ℤ) (x : K r) (n : ℕ) : Prop :=
  (res (embed r a + x) n : ℤ) = a + res x n

theorem stops_iff : Stops a x n ↔ 0 ≤ a + res x n ∧ a + res x n < size r n := by
  constructor
  · intro h
    rw [← show (res (embed r a + x) n : ℤ) = _ from h]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (res_lt _ _)⟩
  · rintro ⟨h₁,h₂⟩
    exact (res_shift x a n).trans (Int.emod_eq_of_lt h₁ h₂)

theorem Stops.step (h : Stops a x n) : Stops a x (n+1) := by
  rw [stops_iff] at h ⊢
  have hl := digit_eq x n
  have hd := (digit x n).isLt
  have hp := Nat.mul_le_mul_left (size r n) (show (digit x n).val + 1 ≤ base r n from hd)
  rw [Nat.mul_add,Nat.mul_one,← show size r (n+1) = size r n * base r n from rfl] at hp
  omega

theorem Stops.mono (h : Stops a x m) (hle : m ≤ n) : Stops a x n := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.step

theorem Stops.digit (h : Stops a x n) : digit (embed r a + x) n = digit x n := by
  have h' := h.step
  unfold Stops at h h'
  rw [digit_eq,digit_eq x] at h'
  apply Fin.ext
  apply Nat.eq_of_mul_eq_mul_left (size_pos r n)
  omega

theorem digit_changes (h : Stops a x (n+1)) (h' : ¬ Stops a x n) :
    digit (embed r a + x) n ≠ digit x n := by
  intro he
  unfold Stops at h h'
  rw [digit_eq,digit_eq x,he] at h
  omega

theorem res_embed (a : ℤ) (n : ℕ) [NeZero (size r n)] :
    (res (embed r a) n : ℤ) = a % size r n := ZMod.val_intCast a

theorem stops_eventually (hx : x ∉ range (embed r)) (a : ℤ) :
    ∀ᶠ n in atTop, Stops a x n := by
  have h (b : ℤ) : ∀ᶠ n in atTop, res (embed r b) n ≠ res x n := by
    have hne : ¬ ∀ m, res (embed r b) m = res x m := fun h ↦ hx ⟨b,res_ext h⟩
    obtain ⟨m,hm⟩ := not_forall.mp hne
    filter_upwards [eventually_ge_atTop m] with n hn he
    exact hm (res_pred hn he)
  filter_upwards [(finite_Icc (-|a|) |a|).eventually_all.mpr (fun b _ ↦ h b)] with n hn
  have hb : (res x n : ℤ) < size r n := Int.ofNat_lt.mpr (res_lt _ _)
  have hl := Int.natCast_nonneg (res x n)
  have hneg := neg_le_abs a
  have hpos := le_abs_self a
  rw [stops_iff]
  constructor
  · by_contra hy
    apply hn (res x n) (mem_Icc.mpr (by omega))
    apply Int.natCast_inj.mp
    rw [res_embed,Int.emod_eq_of_lt hl hb]
  · by_contra hy
    apply hn ((res x n : ℤ) - size r n) (mem_Icc.mpr (by omega))
    apply Int.natCast_inj.mp
    rw [res_embed,Int.sub_emod_right,Int.emod_eq_of_lt hl hb]

end LightMixing.FieldDigits
end
end

/-! ## LightMixing.RankFieldPhase -/

/-! # The odometer probability and finite adjacent digit sums -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits

variable {r : Alphabet} {x y : K r} {m n : ℕ} {a : ℤ}

instance : SecondCountableTopology (K r) := by
  let _ (n : ℕ) : SecondCountableTopology (ZMod (size r n)) :=
    DiscreteTopology.secondCountableTopology_of_countable
  let _ : SecondCountableTopology (Columns r) := inferInstance
  exact TopologicalSpace.Subtype.secondCountableTopology (group r : Set (Columns r))

instance : StandardBorelSpace (K r) :=
  (AddSubgroup.isClosed_topologicalClosure (raw r).range).measurableSet.standardBorel

instance : Infinite (K r) := Infinite.of_injective _ (embed_injective r)

variable (r)

def law : Measure (K r) := addHaarMeasure (wholeCompact (K r))

instance : IsProbabilityMeasure (law r) := ⟨addHaarMeasure_self (K₀ := wholeCompact (K r))⟩

instance : (law r).IsAddHaarMeasure := by unfold law; infer_instance

instance : NullSingletonClass (law r) := by
  constructor
  intro x
  by_contra h
  have hi := (Set.infinite_univ (α := K r)).meas_eq_top
    (μ := law r) ⟨_,h,fun y _ ↦ ((addHaar_singleton (law r) y).trans (addHaar_singleton (law r) x).symm).ge⟩
  exact measure_ne_top _ _ hi

def table (_ : ℕ) (y x : Fin r.q) : r.F := r.label x * r.label y

instance : TopologicalSpace r.F := ⊥
instance : DiscreteTopology r.F := ⟨rfl⟩
instance : BorelSpace r.F := ⟨by rw [borel_eq_top_of_discrete]; rfl⟩

variable {r}

theorem ae_regular : ∀ᵐ x ∂law r, x ∉ range (embed r) :=
  measure_eq_zero_iff_ae_notMem.mp ((countable_range _).measure_zero _)

theorem regular_shift (a : ℤ) (x : K r) :
    embed r a + x ∈ range (embed r) ↔ x ∈ range (embed r) := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b-a,by rw [map_sub,hb,add_sub_cancel_left]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨a+b,map_add _ _ _⟩

def term (x : K r) (n : ℕ) : r.F := table r n (digit x (n+1)) (digit x n)

def phase (x : K r) (n : ℕ) : r.F := ∑ i ∈ Finset.range n, term x i

theorem phase_step (x : K r) (n : ℕ) : phase x (n+1) = phase x n + term x n :=
  Finset.sum_range_succ _ _

theorem phase_local (h : res x (n+1) = res y (n+1)) : phase x n = phase y n := by
  apply Finset.sum_congr rfl
  intro i hi
  have hl := Finset.mem_range.mp hi
  unfold term
  rw [digit_pred (by omega : i+1 < n+1) h,digit_pred (by omega : i < n+1) h]

theorem stops_phase (h : Stops a x n) (hle : n ≤ m) :
    phase (embed r a + x) m - phase x m = phase (embed r a + x) n - phase x n := by
  induction hle with
  | refl => rfl
  | @step k hk ih =>
    rw [phase_step,phase_step,term,term,(h.mono hk).digit,(h.mono hk).step.digit,
      add_sub_add_right_eq_sub,ih]

end LightMixing.FieldDigits
end
end

/-! ## LightMixing.RankFieldJump -/

/-! # The integer skew product cocycle and its cylinder formula -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits

variable {r : Alphabet} {x y : K r} {m n : ℕ} {a : ℤ}

/-- The exceptional orbit of the ordinary integers is given the zero cocycle. -/
def jump (a : ℤ) (x : K r) : r.F :=
  if hx : x ∈ range (embed r) then 0 else
  let n := Nat.find (stops_eventually hx a).exists
  phase (embed r a + x) n - phase x n

theorem jump_at (hx : x ∉ range (embed r)) (h : Stops a x n) :
    jump a x = phase (embed r a + x) n - phase x n := by
  unfold jump
  rw [dite_eq_right hx]
  exact (stops_phase (Nat.find_spec (stops_eventually hx a).exists)
    (Nat.find_min' (stops_eventually hx a).exists h)).symm

theorem jump_add (a b : ℤ) (x : K r) :
    jump (a+b) x = jump a (embed r b + x) + jump b x := by
  by_cases hx : x ∈ range (embed r)
  · simp [jump,hx,(regular_shift b x).mpr hx]
  have hy := mt (regular_shift b x).mp hx
  obtain ⟨n,ha,hb,h⟩ := ((stops_eventually hy a).and
    ((stops_eventually hx b).and (stops_eventually hx (a+b)))).exists
  rw [jump_at hx h,jump_at hy ha,jump_at hx hb,map_add,add_assoc]
  abel

theorem jump_zero (x : K r) : jump 0 x = 0 := by
  simpa [eq_comm] using jump_add 0 0 x

theorem digit_meas (n : ℕ) : Measurable (fun x : K r ↦ digit x n) := by
  let f := fun v : ℕ ↦ if h : v / size r n < base r n then
    (⟨_,h⟩ : Fin (base r n)) else ⟨0,NeZero.pos _⟩
  have he : (fun x : K r ↦ digit x n) = f ∘ (fun x : K r ↦ res x (n+1)) := by
    funext x
    simp only [Function.comp_apply,f,dite_eq_left (show res x (n+1) / size r n < base r n from
      (digit x n).isLt)]
    rfl
  rw [he]
  exact (measurable_of_countable _).comp (res_meas _ _)

theorem phase_meas (n : ℕ) : Measurable (fun x : K r ↦ phase x n) := by
  unfold phase
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_of_countable
    (fun z : Fin (base r (i+1)) × Fin (base r i) ↦ table r i z.1 z.2)).comp
      ((digit_meas _).prodMk (digit_meas _))

theorem stops_meas (a : ℤ) (n : ℕ) : MeasurableSet {x : K r | Stops a x n} := by
  have h : Measurable (fun x : K r ↦ embed r a + x) := measurable_const.add measurable_id
  have hc := measurable_of_countable (fun n : ℕ ↦ (n : ℤ))
  exact measurableSet_eq_fun (hc.comp ((res_meas r n).comp h))
    (measurable_const.add (hc.comp (res_meas _ _)))

theorem jump_meas (a : ℤ) : Measurable (jump (r := r) a) := by
  have hreg : MeasurableSet (range (embed r)) := (countable_range _).measurableSet
  have h : Measurable (fun x : K r ↦ embed r a + x) := measurable_const.add measurable_id
  intro C hC
  have he : jump a ⁻¹' C =
      (range (embed r) ∩ (fun _ : K r ↦ (0 : r.F)) ⁻¹' C) ∪
      ((range (embed r))ᶜ ∩ ⋃ n, {x | Stops a x n} ∩
        (fun x ↦ phase (embed r a + x) n - phase x n) ⁻¹' C) := by
    ext x
    by_cases hx : x ∈ range (embed r)
    · simp [hx,jump]
    simp only [mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion,mem_ofPred_eq,mem_preimage,
      hx,false_and,false_or,not_false_eq_true,true_and]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := (stops_eventually hx a).exists
      exact ⟨n,hn,by rwa [← jump_at hx hn]⟩
    · rintro ⟨n,hn,h⟩
      rwa [jump_at hx hn]
  rw [he]
  exact (hreg.inter (measurable_const hC)).union (hreg.compl.inter
    (MeasurableSet.iUnion fun n ↦ (stops_meas _ _).inter
      ((((phase_meas n).comp h).sub (phase_meas n)) hC)))


/-- The displayed series with R^a has only finitely many nonzero terms
and agrees with the cocycle, simultaneously for every integer shift. -/
theorem series :
    ∀ᵐ x ∂law r, ∀ a : ℤ, ∃ n, (∀ i ≥ n, term (embed r a + x) i - term x i = 0) ∧
      jump a x = ∑ i ∈ Finset.range n, (term (embed r a + x) i - term x i) := by
  filter_upwards [ae_regular] with x hx
  intro a
  obtain ⟨n,hn⟩ := (stops_eventually hx a).exists
  refine ⟨n,fun i hi ↦ ?_,?_⟩
  · rw [term,term,(hn.mono hi).digit,(hn.mono hi).step.digit,sub_self]
  rw [jump_at hx hn,Finset.sum_sub_distrib]
  rfl

end LightMixing.FieldDigits
end
end

/-! ## LightMixing.RankFieldPatch -/

/-! # Editing the digit immediately beyond the last changed digit -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits

variable {r : Alphabet} {x y : K r} {m n : ℕ} {a : ℤ}

def edit (x : K r) (n : ℕ) (d : Fin (base r n)) : ℤ :=
  (size r n : ℤ) * ((d.val : ℤ) - (digit x n).val)

theorem edit_spec (x : K r) (n : ℕ) (d : Fin (base r n)) :
    res (embed r (edit x n d) + x) n = res x n ∧
    digit (embed r (edit x n d) + x) n = d := by
  have e : edit x n d + (res x (n+1) : ℤ) = ((res x n + size r n * d.val : ℕ) : ℤ) := by
    rw [digit_eq,edit]
    push_cast
    ring
  have hl : res x n + size r n * d.val < size r (n+1) := by
    have hd := Nat.mul_le_mul_left (size r n) d.isLt
    rw [Nat.mul_succ] at hd
    rw [size]
    have := res_lt x n
    omega
  have hr : res (embed r (edit x n d) + x) (n+1) = res x n + size r n * d.val := by
    apply Int.natCast_inj.mp
    rw [res_shift,e,Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hl)]
  have H := (Nat.div_mod_unique (size_pos r n)).mpr ⟨hr.symm,res_lt x n⟩
  rw [res_mod _ (Nat.le_succ n)] at H
  exact ⟨H.2,Fin.ext H.1⟩

/-- Shift the next field label by c divided by the change in the final
affected label. This is uniform phase averaging without characters. -/
def newDigit (a : ℤ) (c : r.F) (x : K r) (n : ℕ) : Fin (base r (n+1)) :=
  r.label.symm (r.label (digit x (n+1)) +
    c / (r.label (digit (embed r a + x) n) - r.label (digit x n)))

def patch (a : ℤ) (c : r.F) (n : ℕ) (x : K r) : ℤ :=
  edit x (n+1) (newDigit a c x n)

theorem patch_spec (a : ℤ) (c : r.F) (n : ℕ) (x : K r) :
    res (embed r (patch a c n x) + x) (n+1) = res x (n+1) ∧
    digit (embed r (patch a c n x) + x) (n+1) = newDigit a c x n :=
  edit_spec _ _ _

theorem patch_reverse {c : r.F} (hy : y = embed r (patch a c n x) + x) :
    patch a (-c) n y = -patch a c n x := by
  obtain ⟨hr,hd⟩ := patch_spec a c n x
  rw [← hy] at hr hd
  have he : newDigit a (-c) y n = digit x (n+1) := by
    apply r.label.injective
    rw [newDigit,Equiv.apply_symm_apply,hd,newDigit,Equiv.apply_symm_apply,
      digit_pred (Nat.lt_succ_self n) (shift_res_pred a hr),
      digit_pred (Nat.lt_succ_self n) hr,neg_div,add_neg_cancel_right]
  rw [patch,he,edit,hd,patch,edit]
  ring

theorem patch_jump {c : r.F} (hy : y = embed r (patch a c n x) + x)
    (hx : x ∉ range (embed r)) (hn : Stops a x (n+1)) (hn' : ¬ Stops a x n) :
    jump a y = jump a x + c := by
  obtain ⟨hr,hd⟩ := patch_spec a c n x
  rw [← hy] at hr hd
  have hy' : y ∉ range (embed r) := by rw [hy,regular_shift]; exact hx
  have hs : Stops a y (n+1) := by rwa [stops_iff,hr,← stops_iff]
  have hpres := digit_pred (Nat.lt_succ_self n) hr
  have hpres' := digit_pred (Nat.lt_succ_self n) (shift_res_pred a hr)
  have hchg := digit_changes hn hn'
  have hne : r.label (digit (embed r a + x) n) - r.label (digit x n) ≠ 0 :=
    sub_ne_zero.mpr (r.label.injective.ne hchg)
  rw [jump_at hx hn,jump_at hy' hs,phase_step,phase_step,phase_step,phase_step,
    phase_local hr,phase_local (shift_res_pred a hr)]
  simp only [term,table,hs.digit,hn.digit,hpres',hpres,hd,newDigit,Equiv.apply_symm_apply]
  field_simp
  ring

set_option maxHeartbeats 900000 in
theorem patch_meas (a : ℤ) (c : r.F) (n : ℕ) : Measurable (patch a c n) := by
  let P := fun z : Fin r.q × Fin r.q × Fin r.q ↦
    (size r (n+1) : ℤ) * (((r.label.symm (r.label z.1 +
      c / (r.label z.2.1 - r.label z.2.2))).val : ℤ) - z.1.val)
  have h : Measurable (fun x : K r ↦ embed r a + x) := measurable_const.add measurable_id
  have he : patch a c n = P ∘ (fun x : K r ↦
    (digit x (n+1), digit (embed r a + x) n, digit x n)) := rfl
  rw [he]
  exact (measurable_of_countable P).comp
    ((digit_meas (n+1)).prodMk (((digit_meas n).comp h).prodMk (digit_meas n)))

end LightMixing.FieldDigits
end
end

/-! ## LightMixing.RankFieldRefresh -/

/-! # Uniformity of the endpoint colour for every sufficiently large shift -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits

variable {r : Alphabet} {x y : K r} {m n : ℕ} {a : ℤ}

def Last (a : ℤ) (x : K r) (n : ℕ) : Prop := Stops a x (n+1) ∧ ¬ Stops a x n

theorem Last.unique (h : Last a x n) (h' : Last a x m) : n = m := by
  rcases lt_trichotomy n m with hl|he|hg
  · exact False.elim (h'.2 (h.1.mono hl))
  · exact he
  · exact False.elim (h.2 (h'.1.mono hg))

theorem Last.transfer (h : Last a x n) (he : res y (n+1) = res x (n+1)) :
    Last a y n := by
  simpa only [Last,stops_iff,he,res_pred (Nat.le_succ n) he] using h

theorem last_large (hx : x ∉ range (embed r)) (ha : size r m ≤ a.natAbs) :
    ∃ n, Last a x n ∧ m ≤ n := by
  have hs : ¬ Stops a x m := by
    rw [stops_iff]
    have := res_lt x m
    omega
  let H := (stops_eventually hx a).exists
  have hi : m < Nat.find H := by
    by_contra! ht
    exact hs ((Nat.find_spec H).mono ht)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find H ≠ 0)
  refine ⟨k,⟨?_,Nat.find_min H (by omega)⟩,by omega⟩
  change Stops a x k.succ
  rw [← hk]
  exact Nat.find_spec H

def update (a : ℤ) (c : r.F) (x : K r) : ℤ :=
  if h : ∃ n, Last a x n then patch a c h.choose x else 0

theorem Last.update_eq (h : Last a x n) (c : r.F) :
    update a c x = patch a c n x := by
  have h' : ∃ m, Last a x m := ⟨_,h⟩
  rw [update,dite_eq_left h',(h'.choose_spec.unique h)]

theorem update_meas (a : ℤ) (c : r.F) : Measurable (update a c) := by
  have hl (n : ℕ) : MeasurableSet {x : K r | Last a x n} :=
    (stops_meas _ _).inter (stops_meas _ _).compl
  intro B hB
  have he : update a c ⁻¹' B =
      ((⋃ n, {x | Last a x n})ᶜ ∩ (fun _ ↦ (0 : ℤ)) ⁻¹' B) ∪
        (⋃ n, {x | Last a x n} ∩ patch a c n ⁻¹' B) := by
    ext x
    simp only [mem_inter_iff,mem_union,mem_compl_iff,mem_iUnion,mem_ofPred_eq,mem_preimage]
    by_cases h : ∃ n, Last a x n
    · obtain ⟨n,hn⟩ := h
      constructor
      · intro hx
        exact Or.inr ⟨n,hn,by rwa [← hn.update_eq]⟩
      · rintro (⟨h,_⟩|⟨m,hm,h⟩)
        · exact (h ⟨_,hn⟩).elim
        · rwa [hm.update_eq]
    · simp [update,not_exists.mp h]
  rw [he]
  exact ((MeasurableSet.iUnion hl).compl.inter (measurable_const hB)).union
    (MeasurableSet.iUnion fun n ↦ (hl n).inter (patch_meas _ _ _ hB))

def refresh (a : ℤ) (c : r.F) (x : K r) : K r := embed r (update a c x) + x

theorem refresh_reverse (a : ℤ) (c : r.F) : Function.LeftInverse (refresh a (-c)) (refresh a c) := by
  intro x
  by_cases h : ∃ n, Last a x n
  · obtain ⟨n,hn⟩ := h
    let y := embed r (patch a c n x) + x
    have hy : Last a y n := hn.transfer (patch_spec a c n x).1
    rw [show refresh a c x = y by rw [refresh,hn.update_eq],refresh,hy.update_eq,
      patch_reverse (show y = _ from rfl),map_neg]
    unfold y
    abel
  · simp [refresh,update,h]

def odometer (r : Alphabet) : Mixing.System (Multiplicative ℤ) (K r) where
  measure := law r
  probability := inferInstance
  act g x := embed r g.toAdd + x
  act_one := by funext x; simp
  act_mul := by intro g k; funext x; simp [add_assoc]
  preserves g := measurePreserving_add_left _ _

theorem refresh_preserves (a : ℤ) (c : r.F) :
    MeasurePreserving (refresh a c) (law r) (law r) :=
  let _ : Countable (Multiplicative ℤ) := Multiplicative.ofAdd.surjective.countable
  measurePreserving_orbit_injection (odometer r)
    (a := fun x ↦ Multiplicative.ofAdd (update a c x))
    (fun g ↦ update_meas a c (measurableSet_singleton g.toAdd)) (refresh_reverse a c).injective

theorem refresh_spec (hx : x ∉ range (embed r)) (ha : size r m ≤ a.natAbs) (c : r.F) :
    res (refresh a c x) m = res x m ∧ jump a (refresh a c x) = jump a x + c := by
  obtain ⟨n,h,hm⟩ := last_large hx ha
  rw [refresh,h.update_eq]
  exact ⟨res_pred (Nat.le_succ_of_le hm) (patch_spec _ _ _ _).1,
    patch_jump rfl hx h.1 h.2⟩

end LightMixing.FieldDigits
end
end

/-! ## LightMixing.RankFieldProduct -/

/-! # Independent products of labelled field odometers -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]


abbrev Z := Multiplicative ℤ

variable (r : I → Alphabet)

abbrev K := (i : I) → FieldDigits.K (r i)
abbrev Colour := (i : I) → (r i).F
abbrev Space := K r × Colour r

def order : ℕ := ∏ i, (r i).q

theorem card : Fintype.card (Colour r) = order r := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl (fun i _ ↦
    (Fintype.card_congr (r i).label).symm.trans (Fintype.card_fin _))

instance : NeZero (order r) := ⟨by rw [← card]; exact Fintype.card_ne_zero⟩

theorem order_gt [Nonempty I] : 1 < order r := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (r i).two.trans_le (Nat.le_of_dvd (NeZero.pos (order r))
    (Finset.dvd_prod_of_mem (fun i ↦ (r i).q) (Finset.mem_univ i)))

def law : Measure (K r) := Measure.pi (fun i ↦ FieldDigits.law (r i))

instance : IsProbabilityMeasure (law r) := by unfold law; infer_instance

theorem base_left (x : K r) : MeasurePreserving (x + ·) (law r) (law r) :=
  measurePreserving_pi (fun i ↦ FieldDigits.law (r i)) _
    (f := fun i ↦ (x i + ·)) (fun _ ↦ measurePreserving_add_left _ _)

theorem base_right (x : K r) : MeasurePreserving (· + x) (law r) (law r) :=
  measurePreserving_pi (fun i ↦ FieldDigits.law (r i)) _
    (f := fun i ↦ (· + x i)) (fun _ ↦ measurePreserving_add_right _ _)

def embed : ℤ →+ K r where
  toFun a i := FieldDigits.embed (r i) a
  map_zero' := by funext i; simp
  map_add' := by intro a b; funext i; simp

def odometer : Mixing.System Z (K r) where
  measure := law r
  probability := inferInstance
  act g x := embed r g.toAdd + x
  act_one := by funext x; simp
  act_mul := by intro g k; funext x; simp [add_assoc]
  preserves g := base_left _ _

variable {r}

omit [Fintype I]

def jump (a : ℤ) (x : K r) : Colour r := fun i ↦ FieldDigits.jump a (x i)

theorem jump_meas (a : ℤ) : Measurable (jump (r := r) a) :=
  measurable_pi_iff.mpr fun i ↦
    (FieldDigits.jump_meas (r := r i) a).comp (measurable_pi_apply i)

theorem jump_zero (x : K r) : jump 0 x = 0 :=
  funext fun i ↦ FieldDigits.jump_zero (x i)

theorem jump_add (a b : ℤ) (x : K r) :
    jump (a+b) x = jump a (embed r b + x) + jump b x :=
  funext fun i ↦ FieldDigits.jump_add a b (x i)

def res (x : K r) (n : ℕ) := fun i ↦ FieldDigits.res (x i) n

theorem res_pred {x y : K r} {m n} (h : m ≤ n) (he : res x n = res y n) :
    res x m = res y m :=
  funext fun i ↦ FieldDigits.res_pred h (congrFun he i)

theorem shift_res_pred {x y : K r} {n} (a : ℤ) (he : res x n = res y n) :
    res (embed r a + x) n = res (embed r a + y) n :=
  funext fun i ↦ FieldDigits.shift_res_pred a (congrFun he i)

theorem res_cont (r : I → Alphabet) (n : ℕ) : Continuous (fun x : K r ↦ res x n) :=
  continuous_pi fun i ↦ (FieldDigits.res_cont _ _).comp (continuous_apply i)

end LightMixing.FieldDigits.Joint
end
end

/-! ## LightMixing.RankFieldAverage -/

/-! # Averaging all the endpoint labels at once -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.FieldDigits.Joint

variable {I : Type} [Fintype I]


variable {r : I → Alphabet}

theorem size_dvd (r : I → Alphabet) (i : I) (n) : size (r i) n ∣ order r ^ n := by
  rw [size_eq_pow]
  exact pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun i ↦ (r i).q) (Finset.mem_univ i)) _

def refresh (a : ℤ) (c : Colour r) (x : K r) : K r :=
  fun i ↦ FieldDigits.refresh a (c i) (x i)

theorem refresh_preserves (a : ℤ) (c : Colour r) :
    MeasurePreserving (refresh a c) (law r) (law r) :=
  measurePreserving_pi (fun i ↦ FieldDigits.law (r i)) _
    (f := fun i ↦ FieldDigits.refresh a (c i)) (fun _ ↦ FieldDigits.refresh_preserves _ _)

def Regular (x : K r) := ∀ i, x i ∉ range (FieldDigits.embed (r i))

theorem ae_regular : ∀ᵐ x ∂law r, Regular x :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun j ↦ FieldDigits.law (r j)) i).quasiMeasurePreserving.ae
      FieldDigits.ae_regular

theorem refresh_spec {x : K r} {m : ℕ} {a : ℤ}
    (hx : Regular x) (ha : order r ^ m ≤ a.natAbs) (c : Colour r) :
    res (refresh a c x) m = res x m ∧ jump a (refresh a c x) = jump a x + c := by
  have h (i : I) := FieldDigits.refresh_spec (hx i)
    ((Nat.le_of_dvd (pow_pos (NeZero.pos (order r)) m) (size_dvd r i m)).trans ha) (c i)
  exact ⟨funext fun i ↦ (h i).1,funext fun i ↦ (h i).2⟩

end LightMixing.FieldDigits.Joint
end
end
