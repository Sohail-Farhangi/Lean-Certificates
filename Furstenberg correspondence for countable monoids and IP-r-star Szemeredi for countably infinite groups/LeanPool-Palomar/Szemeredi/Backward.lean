module

public import Mathlib.Combinatorics.Hindman
public import Mathlib.Order.Filter.Curry
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Backward
attribute [local instance] Ultrafilter.mul


/-! Backward recovery, in real L². The probability space need not be standard. -/

abbrev H {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ

variable {X : Type*} {m : MeasurableSpace X} [m₀ : MeasurableSpace X] {μ : Measure X}

def Q (hm : m ≤ m₀) : H μ →L[ℝ] H μ :=
  (lpMeas ℝ ℝ m 2 μ).subtypeL.comp (condExpL2 ℝ ℝ hm)

def U {T : X → X} (hT : MeasurePreserving T μ μ) : H μ →ₗᵢ[ℝ] H μ :=
  Lp.compMeasurePreservingₗᵢ ℝ T hT

def D (hm : m ≤ m₀) {T : X → X} (hT : MeasurePreserving T μ μ) : H μ →L[ℝ] H μ :=
  (Q hm).comp (U hT).toContinuousLinearMap - (U hT).toContinuousLinearMap.comp (Q hm)

variable (hm : m ≤ m₀) {T : X → X} (hT : MeasurePreserving T μ μ) {B : ℝ}

theorem D_apply (x : H μ) : D hm hT x = Q hm (U hT x) - U hT (Q hm x) := rfl

theorem Q_base (x : H μ) : AEStronglyMeasurable[m] (Q hm x) μ :=
  aestronglyMeasurable_condExpL2 (𝕜 := ℝ) hm x

theorem Q_norm (x : H μ) : ‖Q hm x‖ ≤ ‖x‖ := norm_condExpL2_coe_le (𝕜 := ℝ) hm x

theorem U_ae (x : H μ) : U hT x =ᵐ[μ] x ∘ T := Lp.coeFn_compMeasurePreserving x hT

theorem D_norm (x : H μ) : ‖D hm hT x‖ ≤ 2 * ‖x‖ := by
  rw [D_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (Q_norm hm _) (le_refl _)).trans ?_)
  rw [(U hT).norm_map, (U hT).norm_map, two_mul]
  exact add_le_add le_rfl (Q_norm hm _)

theorem energy_ineq (x : H μ) :
    ‖D hm hT x‖ ^ 2 ≤ ‖Q hm (U hT x)‖ ^ 2 - ‖Q hm x‖ ^ 2 +
    2 * ‖x‖ * ‖U hT (Q hm x) - Q hm (U hT (Q hm x))‖ := by
  have h₁ : ⟪Q hm (U hT x), U hT (Q hm x)⟫ =
      ⟪U hT x, Q hm (U hT (Q hm x))⟫ :=
    inner_condExpL2_left_eq_right (𝕜 := ℝ) hm
  have h₂ : ⟪x, Q hm x⟫ = ‖Q hm x‖ ^ 2 :=
    (inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hm x _ (Q_base hm x)).symm.trans
      (real_inner_self_eq_norm_sq _)
  have h := real_inner_le_norm (U hT x) (U hT (Q hm x) - Q hm (U hT (Q hm x)))
  rw [inner_sub_right, (U hT).inner_map_map, h₂, (U hT).norm_map] at h
  rw [D_apply, norm_sub_sq_real, h₁, (U hT).norm_map]
  linarith

def Bdd (B : ℝ) (f : H μ) := ∀ᵐ x ∂μ, ‖f x‖ ≤ B

def Product (z c x : H μ) := (z : X → ℝ) =ᵐ[μ] (c : X → ℝ) * (x : X → ℝ)

theorem Bdd.shift {x : H μ} (hx : Bdd B x) : Bdd B (U hT x) := by
  filter_upwards [U_ae hT x, hT.quasiMeasurePreserving.ae hx] with a ha hb
  rw [ha]
  exact hb

theorem Product.shift {z c x : H μ} (hz : Product z c x) :
    Product (U hT z) (U hT c) (U hT x) := by
  filter_upwards [U_ae hT z, U_ae hT c, U_ae hT x, hT.quasiMeasurePreserving.ae_eq_comp hz]
    with a ha hb hc hd
  rw [Pi.mul_apply, ha, hb, hc]
  exact hd

theorem exists_product {c : H μ} (hc : Bdd B c) (x : H μ) :
    ∃ z : H μ, Product z c x := by
  have h : MemLp ((c : X → ℝ) * (x : X → ℝ)) 2 μ := by
    refine (Lp.memLp x).of_le_mul (c := B)
      ((Lp.aestronglyMeasurable c).mul (Lp.aestronglyMeasurable x)) ?_
    filter_upwards [hc] with y hy
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  exact ⟨h.toLp _, h.coeFn_toLp⟩

theorem Product.change_right {u v c x y : H μ} (hu : Product u c x) (hv : Product v c y)
    (hc : Bdd B c) : ‖u - v‖ ≤ B * ‖x - y‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hu, hv, hc, Lp.coeFn_sub u v, Lp.coeFn_sub x y] with t h₁ h₂ h₃ h₄ h₅
  rw [h₄, h₅, Pi.sub_apply, Pi.sub_apply, h₁, h₂, Pi.mul_apply, Pi.mul_apply, ← mul_sub,
    norm_mul]
  exact mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)

theorem Product.comm {z c x : H μ} (hz : Product z c x) : Product z x c := by
  unfold Product
  rw [mul_comm]
  exact hz

variable [IsProbabilityMeasure μ]

theorem Q_ae (x : H μ) : Q hm x =ᵐ[μ] μ[x|m] := by
  have h := (Lp.memLp x).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  rw [Lp.toLp_coeFn] at h
  exact h

theorem Bdd.cond {x : H μ} (hx : Bdd B x) : Bdd B (Q hm x) := by
  filter_upwards [Q_ae hm x, ae_bdd_norm_condExp_of_ae_bdd_norm (m := m) hx] with y hy hz
  rw [hy]
  exact hz

theorem Product.cond {z c x : H μ} (hz : Product z c x)
    (hc : AEStronglyMeasurable[m] c μ) : Product (Q hm z) c (Q hm x) := by
  have h₁ := ((Lp.memLp z).integrable one_le_two).congr hz
  have h₂ := (Lp.memLp x).integrable one_le_two
  exact (Q_ae hm z).trans ((condExp_congr_ae hz).trans
    ((condExp_mul_of_aestronglyMeasurable_left hc h₁ h₂).trans
      (EventuallyEq.rfl.mul (Q_ae hm x).symm)))

/-- Pulling a base coefficient through the commutator costs two base errors. -/
theorem product_ineq {z c x : H μ} (hz : Product z c x)
    (hc : AEStronglyMeasurable[m] c μ) (b : Bdd B c) (a : Bdd B x) :
    ‖D hm hT z‖ ≤ 2 * B * ‖U hT c - Q hm (U hT c)‖ + B * ‖D hm hT x‖ := by
  have hb := (b.shift hT).cond hm
  obtain ⟨v, hv⟩ := exists_product hb (U hT x)
  obtain ⟨w, hw⟩ := exists_product hb (U hT (Q hm x))
  have h₁ : ‖Q hm (U hT z) - Q hm v‖ ≤ B * ‖U hT c - Q hm (U hT c)‖ := by
    rw [← map_sub]
    exact (Q_norm hm _).trans
      ((hz.shift hT).comm.change_right hv.comm (a.shift hT))
  have h₂ := (hv.cond hm (Q_base hm _)).change_right hw hb
  have h₃ := ((hz.cond hm hc).shift hT).comm.change_right hw.comm ((a.cond hm).shift hT)
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (Q hm (U hT z)) (Q hm v) (U hT (Q hm z))
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (Q hm v) w (U hT (Q hm z))
  rw [norm_sub_rev w] at h₅
  rw [D_apply, D_apply]
  linarith

variable {S : Type*} [Semigroup S] {R : S → X → X}
  (hR : ∀ s, MeasurePreserving (R s) μ μ) (q : Ultrafilter S)

/-- Asymptotic invariance of the bounded base functions. -/
def Stable (hm : m ≤ m₀) : Prop :=
  ∀ (c : H μ) (B : ℝ), AEStronglyMeasurable[m] c μ → Bdd B c →
    Tendsto (fun t => ‖U (hR t) c - Q hm (U (hR t) c)‖) q (𝓝 0)

/-- Real backward recovery by finite sums, with all bounds depending on the tolerance.
Products are specified almost everywhere, avoiding any total product on L². -/
def Recoverable (f : H μ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (B : ℝ) (e : Fin n → H μ) (c z : Fin n → S → H μ),
      (∀ i, Bdd B (e i)) ∧
      (∀ i s, AEStronglyMeasurable[m] (c i s) μ ∧ Bdd B (c i s) ∧
        Product (z i s) (c i s) (U (hR s) (e i))) ∧
      ∀ᶠ s in q, ‖f - ∑ i, z i s‖ < ε

omit [Semigroup S] [IsProbabilityMeasure μ] in
theorem curry_base (hb : Stable hR q hm) (c : S → H μ)
    (hc : ∀ s, AEStronglyMeasurable[m] (c s) μ) (b : ∀ s, Bdd B (c s)) :
    Tendsto (fun p : S × S => ‖U (hR p.2) (c p.1) - Q hm (U (hR p.2) (c p.1))‖)
      ((q : Filter S).curry (q : Filter S)) (𝓝 0) := by
  refine tendsto_def.mpr fun V hV => ?_
  exact eventually_curry_iff.mpr (Eventually.of_forall fun s =>
    tendsto_def.mp (hb (c s) B (hc s) (b s)) V hV)

omit [IsProbabilityMeasure μ] in
theorem U_mul (hmul : ∀ s t, R (s * t) = R s ∘ R t) (s t : S) (e : H μ) :
    U (hR t) (U (hR s) e) = U (hR (s * t)) e := by
  apply Lp.ext
  exact ((U_ae (hR t) _).trans ((hR t).quasiMeasurePreserving.ae_eq_comp
    (U_ae (hR s) _))).trans (by
      apply EventuallyEq.trans _ (U_ae (hR (s * t)) e).symm
      rw [hmul]; exact EventuallyEq.rfl)

/-- Every fixed bounded vector has asymptotically vanishing commutator after one
preliminary translation, in the iterated ultrafilter limit. -/
theorem shifted_error (hq : q * q = q) (hmul : ∀ s t, R (s * t) = R s ∘ R t)
    (hb : Stable hR q hm) {e : H μ} (he : Bdd B e) :
    Tendsto (fun p : S × S => ‖D hm (hR p.2) (U (hR p.1) e)‖)
      ((q : Filter S).curry (q : Filter S)) (𝓝 0) := by
  let F := (q : Filter S).curry (q : Filter S)
  let E (s : S) := ‖Q hm (U (hR s) e)‖ ^ 2
  have bounded : (↑(q.map E) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 (‖e‖ ^ 2)) := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    refine Eventually.of_forall fun s => ⟨sq_nonneg _, ?_⟩
    exact pow_le_pow_left₀ (norm_nonneg _) ((Q_norm hm _).trans
      (le_of_eq ((U (hR s)).norm_map _))) _
  obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds _ bounded
  rw [Ultrafilter.coe_map] at hl
  have hE : Tendsto E q (𝓝 l) := hl
  have hprod : Tendsto (fun p : S × S => p.1 * p.2) F q := by
    intro V hV
    exact (Ultrafilter.eventually_mul q q (fun s => s ∈ V)).mp (hq.symm ▸ hV)
  have hfst : Tendsto (fun p : S × S => p.1) F q := by
    refine tendsto_def.mpr fun V hV => ?_
    exact eventually_curry_iff.mpr (Eventually.mono hV fun _ hs => Eventually.of_forall fun _ => hs)
  have hdiff : Tendsto (fun p : S × S => E (p.1 * p.2) - E p.1) F (𝓝 0) := by
    simpa only [sub_self, Function.comp_def] using (hE.comp hprod).sub (hE.comp hfst)
  have hbase := curry_base hm hR q hb (fun s => Q hm (U (hR s) e))
    (fun _ => Q_base hm _) (fun s => (he.shift (hR s)).cond hm)
  have hsum := hdiff.add (hbase.const_mul (2 * ‖e‖))
  rw [mul_zero, add_zero] at hsum
  have hs : Tendsto (fun p : S × S => ‖D hm (hR p.2) (U (hR p.1) e)‖ ^ 2) F (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun p => ?_) hsum
    have h := energy_ineq hm (hR p.2) (U (hR p.1) e)
    rw [U_mul hR hmul, (U (hR p.1)).norm_map] at h
    exact h
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem product_error (hq : q * q = q) (hmul : ∀ s t, R (s * t) = R s ∘ R t)
    (hb : Stable hR q hm) {e : H μ} (he : Bdd B e) {c z : S → H μ}
    (hz : ∀ s, AEStronglyMeasurable[m] (c s) μ ∧ Bdd B (c s) ∧
      Product (z s) (c s) (U (hR s) e)) :
    Tendsto (fun p : S × S => ‖D hm (hR p.2) (z p.1)‖)
      ((q : Filter S).curry (q : Filter S)) (𝓝 0) := by
  have h₁ := curry_base hm hR q hb c (fun s => (hz s).1) (fun s => (hz s).2.1)
  have h₂ := shifted_error hm hR q hq hmul hb he
  have h := (h₁.const_mul (2 * B)).add (h₂.const_mul B)
  rw [mul_zero, mul_zero, add_zero] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun p =>
    product_ineq hm (hR p.2) (hz p.1).2.2 (hz p.1).1 (hz p.1).2.1 (he.shift (hR p.1))) h

/-- The commutator conclusion of the backward recovery lemma. -/
theorem recoverable_commutes (hq : q * q = q) (hmul : ∀ s t, R (s * t) = R s ∘ R t)
    (hb : Stable hR q hm) {f : H μ} (hf : Recoverable (m := m) hR q f) :
    Tendsto (fun t => ‖Q hm (U (hR t) f) - U (hR t) (Q hm f)‖) q (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    lt_of_lt_of_le ha (norm_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨n, B, e, c, z, he, hz, happrox⟩ := hf (ε / 4) (by positivity)
  have h := tendsto_finsetSum (f := fun i (p : S × S) => ‖D hm (hR p.2) (z i p.1)‖)
    (a := fun _ : Fin n => (0 : ℝ)) Finset.univ
    (fun i _ => product_error hm hR q hq hmul hb (he i) (hz i))
  rw [Finset.sum_const_zero] at h
  have hsmall := eventually_curry_iff.mp (h.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨s, hs, ht⟩ := (happrox.and hsmall).exists
  filter_upwards [ht] with t hts
  change ‖D hm (hR t) f‖ < ε
  let v := ∑ i, z i s
  have hv : ‖D hm (hR t) v‖ < ε / 2 := by
    dsimp [v]
    rw [map_sum]
    exact lt_of_le_of_lt (norm_sum_le _ _) hts
  have herr := D_norm hm (hR t) (f - v)
  rw [map_sub] at herr
  have htri := norm_sub_le_norm_sub_add_norm_sub (D hm (hR t) f) (D hm (hR t) v) 0
  rw [sub_zero, sub_zero] at htri
  change ‖f - v‖ < ε / 4 at hs
  linarith

end Szemeredi.Backward
