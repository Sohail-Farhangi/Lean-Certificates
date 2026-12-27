module

public import Szemeredi.Backward
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace NNReal
namespace Szemeredi.Backward

variable {X S : Type*} {m : MeasurableSpace X} [m₀ : MeasurableSpace X] {μ : Measure X}
  {R : S → X → X} (hR : ∀ s, MeasurePreserving (R s) μ μ) (q : Ultrafilter S)


/-! ## Identification of the backward-recoverable real subspace

Finite partitions of the unshifted space allow uniformly bounded Lipschitz
transformations of approximants without a separate polynomial approximation. -/

theorem Bdd.weaken {a b : ℝ} {f : H μ} (hf : Bdd a f) (h : a ≤ b) : Bdd b f :=
  Eventually.mono hf fun _ hx => le_trans hx h

theorem recoverable_add {f g : H μ} (hf : Recoverable (m := m) hR q f)
    (hg : Recoverable (m := m) hR q g) : Recoverable (m := m) hR q (f + g) := by
  intro ε hε
  obtain ⟨n, B, e, c, z, he, hc, hz⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨k, A, u, d, w, hu, hd, hw⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨n + k, max B A, Fin.append e u, Fin.append c d, Fin.append z w, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (m := n) (n := k) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact (he j).weaken (le_max_left _ _)
    · intro j
      rw [Fin.append_right]
      exact (hu j).weaken (le_max_right _ _)
  · intro i
    refine Fin.addCases (m := n) (n := k) ?_ ?_ i
    · intro j s
      simp only [Fin.append_left]
      exact ⟨(hc j s).1, (hc j s).2.1.weaken (le_max_left _ _), (hc j s).2.2⟩
    · intro j s
      simp only [Fin.append_right]
      exact ⟨(hd j s).1, (hd j s).2.1.weaken (le_max_right _ _), (hd j s).2.2⟩
  · filter_upwards [hz, hw] with s hs ht
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hs ht).trans_eq (add_halves ε))

theorem recoverable_closed : IsClosed {f : H μ | Recoverable (m := m) hR q f} := by
  refine isClosed_of_closure_subset ?_
  intro f hf ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  obtain ⟨n, B, e, c, z, he, hc, hz⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨n, B, e, c, z, he, hc, ?_⟩
  rw [dist_eq_norm] at hfg
  filter_upwards [hz] with s hs
  exact (norm_sub_le_norm_sub_add_norm_sub _ g _).trans_lt
    ((add_lt_add hfg hs).trans_eq (add_halves ε))

/-- The fixed vectors may be replaced by simple functions with arbitrarily small
additional error, uniformly in the translating element. -/
theorem simple_approx {f : H μ} (hf : Recoverable (m := m) hR q f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (d : Fin n → SimpleFunc X ℝ) (c : Fin n → S → H μ) (v : S → H μ),
      (∀ i s, AEStronglyMeasurable[m] (c i s) μ) ∧
      (∀ s, ∀ᵐ x ∂μ, v s x = ∑ i, c i s x * d i (R s x)) ∧
      ∀ᶠ s in q, ‖f - v s‖ < ε := by
  obtain ⟨n, B, e, c, z, _, hc, hz⟩ := hf (ε / 2) (half_pos hε)
  let F (g : Fin n → H μ) := ∑ i, B * ‖e i - g i‖
  have hF : Continuous F := by unfold F; fun_prop
  have hD : DenseRange (Pi.map (fun _ : Fin n => (Subtype.val : Lp.simpleFunc ℝ 2 μ → H μ))) :=
    DenseRange.piMap fun _ => Lp.simpleFunc.denseRange (by simp)
  obtain ⟨u, hu⟩ := hD.exists_mem_open
    (isOpen_lt hF (continuous_const (y := ε / 2))) ⟨e, by simpa [F] using half_pos hε⟩
  change ∑ i, B * ‖e i - (u i : H μ)‖ < ε / 2 at hu
  choose w hw using fun i s => exists_product (hc i s).2.1 (U (hR s) (u i))
  refine ⟨n, fun i => Lp.simpleFunc.toSimpleFunc (u i), c, fun s => ∑ i, w i s,
    fun i s => (hc i s).1, ?_, ?_⟩
  · intro s
    have hi : ∀ᵐ x ∂μ, ∀ i, w i s x =
        c i s x * Lp.simpleFunc.toSimpleFunc (u i) (R s x) := by
      refine ae_all_iff.mpr fun i => ?_
      filter_upwards [hw i s, U_ae (hR s) (u i), (hR s).quasiMeasurePreserving.ae_eq_comp
        (Lp.simpleFunc.toSimpleFunc_eq_toFun (u i))] with x ha hb hd
      rw [ha, Pi.mul_apply, hb]
      exact congrArg (fun t => c i s x * t) hd.symm
    filter_upwards [hi, Lp.coeFn_fun_finsetSum Finset.univ (fun i => w i s)] with x hx hy
    exact hy.trans (Finset.sum_congr rfl fun i _ => hx i)
  · filter_upwards [hz] with s hs
    have hv : ‖∑ i, z i s - ∑ i, w i s‖ < ε / 2 := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt (Finset.sum_le_sum ?_) hu)
      intro i _
      have h := (hc i s).2.2.change_right (hw i s) (hc i s).2.1
      rw [← map_sub, (U (hR s)).norm_map] at h
      exact h
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add hs hv).trans_eq (add_halves ε))

theorem finite_code {n : ℕ} (d : Fin n → SimpleFunc X ℝ) :
    ∃ (k : ℕ) (key : X → Fin k) (val : Fin k → Fin n → ℝ),
      (∀ i, MeasurableSet {x | key x = i}) ∧ ∀ x i, val (key x) i = d i x := by
  classical
  let K := (i : Fin n) → ↥(d i).range
  let code (x : X) : K := fun i => ⟨d i x, SimpleFunc.mem_range.mpr ⟨x, rfl⟩⟩
  let e := Fintype.equivFin K
  refine ⟨_, fun x => e (code x), fun j i => (e.symm j i).val, ?_, ?_⟩
  · intro j
    have he : {x | e (code x) = j} = ⋂ i, d i ⁻¹' {(e.symm j i).val} := by
      ext x
      simp only [Set.mem_ofPred_eq, ← e.eq_symm_apply, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h i => congrArg Subtype.val (congrFun h i),
        fun h => funext fun i => Subtype.ext (h i)⟩
    rw [he]
    exact MeasurableSet.iInter fun i => (d i).measurableSet_fiber _
  · intro x i
    change (e.symm (e (code x)) i).val = d i x
    rw [e.symm_apply_apply]

theorem decode_meas {n : ℕ} {c : Fin n → H μ} (hc : ∀ i, AEStronglyMeasurable[m] (c i) μ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (v : Fin n → ℝ) :
    AEStronglyMeasurable[m] (fun x => φ (∑ i, c i x * v i)) μ := by
  apply hφ.comp_aestronglyMeasurable
  suffices ∀ I : Finset (Fin n), AEStronglyMeasurable[m] (fun x => ∑ i ∈ I, c i x * v i) μ from
    this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((hc i).mul_const _).add ih

variable [IsProbabilityMeasure μ]

set_option maxHeartbeats 800000 in
/-- Apply a bounded Lipschitz function to a recoverable, using the common finite
partition of the simple test functions to encode its new coefficients. -/
theorem recoverable_lipschitz {f g : H μ} (hf : Recoverable (m := m) hR q f)
    {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) (hg : (g : X → ℝ) =ᵐ[μ] fun x => φ (f x)) :
    Recoverable (m := m) hR q g := by
  intro ε hε
  have hδ : 0 < ε / (↑L + 1) := by positivity
  obtain ⟨n, d, c, v, hc, hv, hsmall⟩ := simple_approx hR q hf hδ
  obtain ⟨k, key, val, hkey, hval⟩ := finite_code d
  let a (j : Fin k) (s : S) (x : X) := φ (∑ i, c i s x * val j i)
  have ha (j : Fin k) (s : S) : MemLp (a j s) 2 μ :=
    MemLp.of_bound (decode_meas (c := fun i => c i s)
      (fun i => Lp.aestronglyMeasurable _) hφ.continuous (val j)) B (Eventually.of_forall
        fun _ => hB _)
  let b (j : Fin k) (s : S) := (ha j s).toLp (a j s)
  have hba (j : Fin k) (s : S) : b j s =ᵐ[μ] a j s := (ha j s).coeFn_toLp
  have hb (j : Fin k) (s : S) : Bdd (max B 1) (b j s) := by
    filter_upwards [hba j s] with x hx
    rw [hx]
    exact (hB _).trans (le_max_left _ _)
  let e (j : Fin k) : H μ := indicatorConstLp 2 (hkey j) (measure_ne_top μ _) 1
  have he (j : Fin k) : e j =ᵐ[μ] {x | key x = j}.indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  choose z hz using fun j s => exists_product (hb j s) (U (hR s) (e j))
  refine ⟨k, max B 1, e, b, z, ?_, ?_, ?_⟩
  · intro j
    filter_upwards [he j] with x hx
    rw [hx, Set.indicator]
    split
    · simp
    · simp
  · intro j s
    exact ⟨(decode_meas (c := fun i => c i s) (fun i => hc i s)
      hφ.continuous (val j)).congr (hba j s).symm, hb j s, hz j s⟩
  · filter_upwards [hsmall] with s hs
    have hcalc : ∀ᵐ x ∂μ, ∀ j, z j s x =
        a j s x * {y | key y = j}.indicator (fun _ => 1) (R s x) := by
      refine ae_all_iff.mpr fun j => ?_
      filter_upwards [hz j s, hba j s, U_ae (hR s) (e j),
        (hR s).quasiMeasurePreserving.ae_eq_comp (he j)] with x h₁ h₂ h₃ h₄
      rw [h₁, Pi.mul_apply, h₂, h₃, h₄]
      rfl
    have hsum : ∀ᵐ x ∂μ, (∑ j, z j s : H μ) x = φ (v s x) := by
      filter_upwards [hcalc, Lp.coeFn_fun_finsetSum Finset.univ (fun j => z j s),
        hv s] with x hx hy h
      rw [hy, Finset.sum_eq_single (key (R s x))]
      · rw [hx, Set.indicator_of_mem (show R s x ∈ _ from rfl), mul_one, h]
        simp only [a, hval]
      · intro j _ hj
        rw [hx, Set.indicator_of_notMem (show R s x ∉ _ from Ne.symm hj), mul_zero]
      · simp
    have herr : ‖g - ∑ j, z j s‖ ≤ ↑L * ‖f - v s‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub g (∑ j, z j s), Lp.coeFn_sub f (v s), hg, hsum]
        with x h₁ h₂ h₃ h₄
      rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₃, h₄]
      exact hφ.norm_sub_le _ _
    have h := (lt_div_iff₀ (show 0 < (↑L : ℝ) + 1 by positivity)).mp hs
    exact herr.trans_lt (by linarith [norm_nonneg (f - v s)])

theorem recoverable_base_bounded {f : H μ} (hf : AEStronglyMeasurable[m] f μ)
    {B : ℝ} (hB : Bdd B f) : Recoverable (m := m) hR q f := by
  intro ε hε
  let e : H μ := Lp.const 2 μ 1
  refine ⟨1, max B 1, fun _ => e, fun _ _ => f, fun _ _ => f, ?_, ?_, ?_⟩
  · intro _
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
    change ‖(Lp.const 2 μ (1 : ℝ)) x‖ ≤ max B 1
    rw [hx]
    simp
  · intro _ s
    refine ⟨hf, hB.weaken (le_max_left _ _), ?_⟩
    filter_upwards [U_ae (hR s) e, (hR s).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_const 2 μ (1 : ℝ))] with x hx hy
    rw [Pi.mul_apply, hx]
    rw [show (e ∘ R s) x = 1 from hy, mul_one]
  · exact Eventually.of_forall fun _ => by simpa using hε

omit [IsProbabilityMeasure μ] in
theorem norm_sq_integral (u : H μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

/-- Bounded pointwise convergence suffices to pass to the limit. -/
theorem bounded_limit {g : ℕ → H μ} {f : H μ} {B : ℝ}
    (hB : ∀ n, Bdd B (g n)) (hf : Bdd B f)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Tendsto g atTop (𝓝 f) := by
  have hs : Tendsto (fun n => ∫ x, ((g n - f : H μ) x) ^ 2 ∂μ) atTop
      (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (B + B) ^ 2)
      (fun n => ((Lp.aestronglyMeasurable (g n - f)).pow _)) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [hB n, hf, Lp.coeFn_sub (g n) f] with x hg hx hsub
      rw [hsub, Pi.sub_apply, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hg hx)) _
    · filter_upwards [h, ae_all_iff.mpr fun n => Lp.coeFn_sub (g n) f] with x hx hsub
      simpa only [hsub, Pi.sub_apply, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        using (hx.sub (tendsto_const_nhds (x := f x))).pow 2
  simp only [← norm_sq_integral, integral_zero] at hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

def ramp (a c : ℝ) (n : ℕ) (x : ℝ) := c * min (max ((n : ℝ) * (x - a)) 0) 1

theorem ramp_bound (a c : ℝ) (n : ℕ) (x : ℝ) : ‖ramp a c n x‖ ≤ ‖c‖ := by
  unfold ramp
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
  exact min_le_right _ _

theorem ramp_lipschitz (a c : ℝ) (n : ℕ) :
    LipschitzWith (‖c‖₊ * ‖(n : ℝ)‖₊) (ramp a c n) := by
  have h : LipschitzWith ‖(n : ℝ)‖₊ (fun x : ℝ => (n : ℝ) * (x - a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, sub_sub_sub_cancel_right, norm_mul]
    exact le_rfl
  have g : LipschitzWith ‖c‖₊ (fun x : ℝ => c * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
    exact le_rfl
  exact g.comp ((h.max_const 0).min_const 1)

theorem ramp_eventually (a c x : ℝ) :
    ∀ᶠ n in atTop, ramp a c n x = if a < x then c else 0 := by
  by_cases h : a < x
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - a))
    filter_upwards [eventually_ge_atTop N] with n hn
    have h' : 1 ≤ (n : ℝ) * (x - a) :=
      (div_lt_iff₀ (sub_pos.mpr h)).mp (hN.trans_le (Nat.cast_le.mpr hn)) |>.le
    rw [ramp, min_eq_right (h'.trans (le_max_left _ _)), mul_one, ite_eq_left h]
  · exact Eventually.of_forall fun n => by
      have h' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
        (sub_nonpos.mpr (le_of_not_gt h))
      rw [ramp, max_eq_right h', min_eq_left zero_le_one, mul_zero, ite_eq_right h]

variable {A B : Set X}

/-- The real indicator viewed as a member of L². -/
def ind (μ : Measure X) [IsProbabilityMeasure μ] (ha : MeasurableSet A) (c : ℝ) : H μ :=
  indicatorConstLp 2 ha (measure_ne_top μ A) c

theorem ind_ae (ha : MeasurableSet A) (c : ℝ) :
    ind μ ha c =ᵐ[μ] A.indicator (fun _ => c) := indicatorConstLp_coeFn

theorem ind_bdd (ha : MeasurableSet A) (c : ℝ) : Bdd ‖c‖ (ind μ ha c) := by
  filter_upwards [ind_ae (μ := μ) ha c] with x hx
  rw [hx, Set.indicator]
  split <;> simp

def GoodSet (A : Set X) : Prop :=
  ∃ ha : MeasurableSet A, ∀ c, Recoverable (m := m) hR q (ind μ ha c)

theorem base_good (hm : m ≤ m₀) (ha : MeasurableSet[m] A) : GoodSet (m := m) hR q A := by
  refine ⟨hm A ha, fun c => recoverable_base_bounded hR q ?_ (ind_bdd (hm A ha) c)⟩
  exact mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ) |>.mp
    (mem_lpMeas_indicatorConstLp hm ha (measure_ne_top μ A))

theorem good_level {f : H μ} (hf : Recoverable (m := m) hR q f)
    (a : ℝ) (ha : MeasurableSet A) (hA : ∀ᵐ x ∂μ, x ∈ A ↔ a < f x) :
    GoodSet (m := m) hR q A := by
  refine ⟨ha, ?_⟩
  intro c
  have hmem (n : ℕ) : MemLp (fun x => ramp a c n (f x)) 2 μ :=
    MemLp.of_bound ((ramp_lipschitz a c n).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f)) ‖c‖ (Eventually.of_forall fun _ => ramp_bound _ _ _ _)
  let u (n : ℕ) := (hmem n).toLp _
  have hu (n : ℕ) : u n =ᵐ[μ] fun x => ramp a c n (f x) := (hmem n).coeFn_toLp
  have hb (n : ℕ) : Bdd ‖c‖ (u n) := by
    filter_upwards [hu n] with x hx
    rw [hx]
    exact ramp_bound _ _ _ _
  have hlim : Tendsto u atTop (𝓝 (ind μ ha c)) := by
    refine bounded_limit hb (ind_bdd _ _) ?_
    filter_upwards [hA, ae_all_iff.mpr hu, ind_ae (μ := μ) ha c] with x hx hy hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ramp_eventually a c (f x)] with n hn
    rw [hy n, hn, hz, Set.indicator]
    split
    · exact (ite_eq_left (hx.mp (by assumption))).symm
    · exact (ite_eq_right (mt hx.mpr (by assumption))).symm
  exact (recoverable_closed (m := m) hR q).mem_of_tendsto hlim
    (Eventually.of_forall fun n =>
      recoverable_lipschitz hR q hf (ramp_lipschitz a c n) (ramp_bound _ _ _) (hu n))

theorem good_union (ha : GoodSet (m := m) hR q A) (hb : GoodSet (m := m) hR q B) :
    GoodSet (m := m) hR q (A ∪ B) := by
  obtain ⟨ha, h⟩ := ha
  obtain ⟨hb, k⟩ := hb
  apply good_level hR q (recoverable_add hR q (h 1) (k 1)) 0 (ha.union hb)
  filter_upwards [ind_ae (μ := μ) ha 1, ind_ae (μ := μ) hb 1,
    Lp.coeFn_add (ind μ ha 1) (ind μ hb 1)] with x hx hy hz
  rw [hz, Pi.add_apply, hx, hy]
  by_cases ha' : x ∈ A <;> by_cases hb' : x ∈ B <;> simp [ha', hb']

theorem good_compl (hm : m ≤ m₀) (ha : GoodSet (m := m) hR q A) :
    GoodSet (m := m) hR q Aᶜ := by
  obtain ⟨ha, h⟩ := ha
  obtain ⟨hb, k⟩ := base_good hR q hm (MeasurableSet.univ (α := X))
  apply good_level hR q (recoverable_add hR q (h (-1)) (k 1)) 0 ha.compl
  filter_upwards [ind_ae (μ := μ) ha (-1), ind_ae (μ := μ) hb 1,
    Lp.coeFn_add (ind μ ha (-1)) (ind μ hb 1)] with x hx hy hz
  rw [hz, Pi.add_apply, hx, hy]
  by_cases hx' : x ∈ A <;> simp [hx']

theorem good_iUnion (A : ℕ → Set X) (hA : ∀ n, GoodSet (m := m) hR q (A n)) :
    GoodSet (m := m) hR q (⋃ n, A n) := by
  have hi : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion fun n => (hA n).choose
  have hacc (n : ℕ) : GoodSet (m := m) hR q (Set.accumulate A n) := by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact hA 0
    | succ n ih => rw [Set.accumulate_succ]; exact good_union hR q ih (hA _)
  choose ha hs using hacc
  refine ⟨hi, ?_⟩
  intro c
  have hlim : Tendsto (fun n => ind μ (ha n) c) atTop (𝓝 (ind μ hi c)) := by
    refine bounded_limit (fun n => ind_bdd (ha n) c) (ind_bdd hi c) ?_
    filter_upwards [ae_all_iff.mpr (fun n => ind_ae (μ := μ) (ha n) c),
      ind_ae (μ := μ) hi c] with x hx hy
    refine tendsto_const_nhds.congr' ?_
    by_cases hx' : x ∈ ⋃ n, A n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx'
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [hx n, hy, Set.indicator_of_mem hx',
        Set.indicator_of_mem (Set.mem_accumulate.mpr ⟨k, hn, hk⟩)]
    · exact Eventually.of_forall fun n => by
        change ind μ hi c x = ind μ (ha n) c x
        rw [hx n, hy, Set.indicator_of_notMem hx',
          Set.indicator_of_notMem (show x ∉ Set.accumulate A n from
            fun h => hx' (Set.accumulate_subset_iUnion n h))]
  exact (recoverable_closed (m := m) hR q).mem_of_tendsto hlim
    (Eventually.of_forall fun n => hs n c)

/-- The sub-σ-algebra of recoverable events. -/
@[instance_reducible] def factor (hm : m ≤ m₀) : MeasurableSpace X where
  MeasurableSet' := GoodSet (m := m) hR q
  measurableSet_empty := base_good hR q hm (@MeasurableSet.empty X m)
  measurableSet_compl _ := good_compl hR q hm
  measurableSet_iUnion := good_iUnion hR q

theorem base_le_factor (hm : m ≤ m₀) : m ≤ factor hR q hm :=
  fun _ ha => base_good hR q hm ha

theorem factor_le (hm : m ≤ m₀) : factor hR q hm ≤ m₀ :=
  fun _ ha => (show GoodSet (m := m) hR q _ from ha).choose

/-- The real recoverables are exactly L² of the recoverable factor. -/
theorem recoverable_iff (hm : m ≤ m₀) (f : H μ) :
    Recoverable (m := m) hR q f ↔ f ∈ lpMeas ℝ ℝ (factor hR q hm) 2 μ := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  constructor
  · intro hf
    have h : Measurable[factor hR q hm] (f : X → ℝ) := by
      apply measurable_of_Ioi
      intro a
      exact good_level hR q hf a ((Lp.stronglyMeasurable f).measurable measurableSet_Ioi)
        (Eventually.of_forall fun _ => Iff.rfl)
    exact h.stronglyMeasurable.aestronglyMeasurable
  · refine Lp.induction_stronglyMeasurable (factor_le hR q hm) (by simp)
      (Recoverable (m := m) hR q) ?_ ?_ ?_ f
    · intro c A hA hμ
      obtain ⟨ha, h⟩ := (show GoodSet (m := m) hR q A from hA)
      rw [Lp.simpleFunc.coe_indicatorConst]
      exact h c
    · intro _ _ _ _ _ _ _ hf hg
      exact recoverable_add hR q hf hg
    · exact (recoverable_closed (m := m) hR q).preimage continuous_subtype_val

end Szemeredi.Backward
