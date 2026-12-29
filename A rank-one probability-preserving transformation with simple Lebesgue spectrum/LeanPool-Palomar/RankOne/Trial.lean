module

public import OAI.Analysis.Littlewood.BinaryPacket

/-!
# A finite sequence of choices on a torus

Think of R i as the mass left after i choices. The i-th drop R i − R (i+1)
has a predictable term p R i. Subtracting it gives the centered coefficient
(1 − p) R i − R (i+1). Its Fourier modes carry the label i.

To choose the next residual A, start at (1 − p) R and use fresh cosine
coordinates to add A (R − A) cos θ. The mixed moment with R stays fixed.
Every update increases the second moment by half the mean square of
A (R − A). The estimate in Trial.gain forces the defect to become small
in finitely many updates. The induction in scheme_exists then controls
the total coefficient energy and the last residual at once.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Complex UnitAddTorus
open scoped Topology ComplexConjugate
open OAI.AsymptoticallyMinimalLittlewood.Auxiliary

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Tor (n : ℕ) := Fin n → UnitAddCircle
abbrev Freq (n : ℕ) := Fin n → ℤ

/-- Residual mass after i steps. The first success has mass R i - R (i+1). -/
def Decreasing (M : ℕ) (R : ℕ → ℝ) : Prop :=
  R 0 = 1 ∧ (∀ i, 0 ≤ R i ∧ R i ≤ 1) ∧ ∀ i < M, R (i+1) ≤ R i

def centered (p : ℝ) (R : ℕ → ℝ) (i : ℕ) : ℝ := (1-p)*R i - R (i+1)

abbrev TowerFn (n : ℕ) := ℕ → Tor n → ℝ

def coeff {n : ℕ} (p : ℝ) (R : TowerFn n) (i : ℕ) (y : Tor n) : ℝ :=
  centered p (fun j ↦ R j y) i

def Trig {n : ℕ} (A : Tor n → ℝ) : Prop :=
  (fun y ↦ (A y : ℂ)) ∈ spectrumSpan (fun _ ↦ True)

def Tagged {n : ℕ} (L : Freq n → ℕ) (i : ℕ) (A : Tor n → ℝ) : Prop :=
  (fun y ↦ (A y : ℂ)) ∈ spectrumSpan (fun s ↦ primitive n s ∧ L s = i)

variable {n M : ℕ} {p : ℝ}

def extTag (M : ℕ) (L : Freq n → ℕ) (s : Freq (n+1)) : ℕ :=
  if s 0 = 0 then L (Fin.tail s) else M

lemma Trig.one (n : ℕ) : Trig (n := n) (fun _ ↦ 1) := by
  simpa only [Trig,Complex.ofReal_one,Pi.one_def] using allSpectrum_one n

lemma Trig.sub {A B : Tor n → ℝ} (ha : Trig A) (hb : Trig B) :
    Trig (fun x ↦ A x - B x) := by
  simp only [Trig, Complex.ofReal_sub]
  exact (spectrumSpan (fun _ ↦ True)).sub_mem ha hb

lemma Trig.mul {A B : Tor n → ℝ} (ha : Trig A) (hb : Trig B) :
    Trig (fun x ↦ A x * B x) := by
  simp only [Trig, Complex.ofReal_mul]
  exact allSpectrum_mul ha hb

lemma Trig.smul {A : Tor n → ℝ} (ha : Trig A) (t : ℝ) :
    Trig (fun x ↦ t * A x) := by
  simp only [Trig, Complex.ofReal_mul]
  exact (spectrumSpan (fun _ ↦ True)).smul_mem (t : ℂ) ha

lemma Trig.lift {A : Tor n → ℝ} (ha : Trig A) :
    Trig (n := n+1) (fun x ↦ A (Fin.tail x)) := by
  have ho := spectrumSpan_lift (Q := fun _ ↦ True) 0 (fun _ _ ↦ trivial) ha
  simpa only [fourier_zero, one_mul, Trig] using ho

lemma Tagged.lift {L : Freq n → ℕ} {i : ℕ} {A : Tor n → ℝ} (ha : Tagged L i A) :
    Tagged (extTag M L) i (fun x ↦ A (Fin.tail x)) := by
  have ho := spectrumSpan_lift (Q := fun s ↦ primitive (n+1) s ∧ extTag M L s = i)
    0 (fun s hs ↦ by simp [primitive,extTag,hs.1,hs.2]) ha
  simpa only [fourier_zero, one_mul, Tagged] using ho

lemma Tagged.trig {L : Freq n → ℕ} {i : ℕ} {A : Tor n → ℝ} (ha : Tagged L i A) :
    Trig A := spectrumSpan_mono (Q := fun _ ↦ True) (fun _ _ ↦ trivial) ha

lemma Tagged.sub {L : Freq n → ℕ} {i : ℕ} {A B : Tor n → ℝ}
    (ha : Tagged L i A) (hb : Tagged L i B) : Tagged L i (fun x ↦ A x - B x) := by
  simp only [Tagged, Complex.ofReal_sub]
  exact (spectrumSpan _).sub_mem ha hb

lemma Trig.perturb {A : Tor n → ℝ} (ha : Trig A) (L : Freq n → ℕ) (M : ℕ) :
    Tagged (extTag M L) M (fun x ↦ A (Fin.tail x) * cosine (x 0)) := by
  let Q := fun s ↦ primitive (n+1) s ∧ extTag M L s = M
  have hp := spectrumSpan_lift (Q := Q) 1 (fun s _ ↦ by simp [Q, primitive, extTag]) ha
  have hm := spectrumSpan_lift (Q := Q) (-1) (fun s _ ↦ by simp [Q, primitive, extTag]) ha
  unfold Tagged
  convert (spectrumSpan Q).smul_mem (1/2:ℂ) ((spectrumSpan Q).add_mem hp hm) using 1
  ext x
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Complex.ofReal_mul,cosine_cast]
  ring

structure Scheme (p : ℝ) (M : ℕ) where
  n : ℕ
  R : TowerFn n
  tag : Freq n → ℕ
  dec : ∀ y, Decreasing M (fun i ↦ R i y)
  cont : ∀ i, Continuous (R i)
  trig : ∀ i, Trig (R i)
  spec : ∀ i < M, Tagged tag i (coeff p R i)

def sqMass (f : Tor n → ℝ) : ℝ := ∫ x, f x ^ 2

lemma sqMass_lift {f : Tor n → ℝ} (hf : Continuous f) :
    sqMass (n := n+1) (fun x ↦ f (Fin.tail x)) = sqMass f := by
  unfold sqMass
  rw [integral_pi_cons_rev _ (by fun_prop)]
  simp

namespace Scheme

def E (S : Scheme p M) := ∑ i ∈ Finset.range M, sqMass (coeff p S.R i)
def B (S : Scheme p M) := sqMass (S.R M)

@[fun_prop]
lemma cont_coeff (S : Scheme p M) (i : ℕ) : Continuous (coeff p S.R i) := by
  unfold coeff centered
  have := S.cont
  fun_prop

abbrev lift (S : Scheme p M) : Scheme p M where
  n := S.n+1
  R i x := S.R i (Fin.tail x)
  tag := extTag M S.tag
  dec x := S.dec (Fin.tail x)
  cont i := (S.cont i).comp (by fun_prop)
  trig i := (S.trig i).lift
  spec i hi := (S.spec i hi).lift

@[simp] lemma lift_E (S : Scheme p M) : S.lift.E = S.E := by
  apply Finset.sum_congr rfl
  intro i _
  exact sqMass_lift (S.cont_coeff i)

@[simp] lemma lift_B (S : Scheme p M) : S.lift.B = S.B := sqMass_lift (S.cont M)

def zero (p : ℝ) : Scheme p 0 where
  n := 0
  R _ _ := 1
  tag _ := 0
  dec y := ⟨rfl,fun _ ↦ ⟨zero_le_one,le_rfl⟩,by simp⟩
  cont _ := continuous_const
  trig _ := Trig.one _
  spec := by simp

end Scheme

/-- Extend a scheme by proposing a new residual A in [0,R M].
The mixed moment stays fixed as we polarize the proposal. -/
structure Trial (p : ℝ) (M : ℕ) where
  S : Scheme p M
  A : Tor S.n → ℝ
  ca : Continuous A
  ta : Trig A
  bounds : ∀ y, 0 ≤ A y ∧ A y ≤ S.R M y
  cov : (∫ x, S.R M x * A x) = (1-p) * S.B
  spec : Tagged S.tag M (fun y ↦ (1-p) * S.R M y - A y)

namespace Trial

def start (S : Scheme p M) (hp : 0 < p) (hp' : p < 1) : Trial p M where
  S := S
  A x := (1-p)*S.R M x
  ca := continuous_const.mul (S.cont M)
  ta := (S.trig M).smul _
  bounds y := by
    have h := ((S.dec y).2.1 M).1
    have : 0 ≤ S.R M y := h
    exact ⟨mul_nonneg (by linarith) this, mul_le_of_le_one_left this (by linarith)⟩
  cov := by
    unfold Scheme.B sqMass
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  spec := by
    simp only [Tagged,sub_self,Complex.ofReal_zero]
    exact (spectrumSpan _).zero_mem

def finish (T : Trial p M) : Scheme p (M+1) where
  n := T.S.n
  tag := T.S.tag
  R i := if i = M+1 then T.A else T.S.R i
  dec y := by
    refine ⟨by simpa using (T.S.dec y).1, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact ⟨(T.bounds y).1,(T.bounds y).2.trans (((T.S.dec y).2.1 M).2)⟩
      · exact (T.S.dec y).2.1 i
    · intro i hi
      by_cases h : i = M
      · subst i
        simpa using (T.bounds y).2
      · simp only [ite_eq_right (show i+1 ≠ M+1 by omega), ite_eq_right (show i ≠ M+1 by omega)]
        exact (T.S.dec y).2.2 i (by omega)
  cont i := by split; exact T.ca; exact T.S.cont _
  trig i := by split; exact T.ta; exact T.S.trig _
  spec i hi := by
    unfold coeff centered
    by_cases h : i = M
    · subst i
      simpa [coeff, centered] using T.spec
    · simp only [ite_eq_right (show i+1 ≠ M+1 by omega),ite_eq_right (show i ≠ M+1 by omega)]
      exact T.S.spec i (show i < M by omega)

def defect (T : Trial p M) (y : Tor T.S.n) := T.A y * (T.S.R M y - T.A y)

@[fun_prop] lemma cont_defect (T : Trial p M) : Continuous T.defect :=
  T.ca.mul ((T.S.cont M).sub T.ca)

def advance (T : Trial p M) : Trial p M where
  S := T.S.lift
  A x := T.A (Fin.tail x) + T.defect (Fin.tail x) * cosine (x 0)
  ca := (T.ca.comp (by fun_prop)).add
    ((T.cont_defect.comp (by fun_prop)).mul (cosine_continuous.comp (continuous_apply 0)))
  ta := by
    have h := (T.ta.mul ((T.S.trig M).sub T.ta)).perturb T.S.tag M
    have ha := T.ta.lift
    unfold Trig at *
    simp only [Complex.ofReal_add]
    exact (spectrumSpan _).add_mem ha h.trig
  bounds x := by
    let y := Fin.tail x
    have hb := T.bounds y
    have hr : T.S.R M y ≤ 1 := ((T.S.dec y).2.1 M).2
    have hd : 0 ≤ T.defect y := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
    have h1 : T.defect y ≤ T.A y := mul_le_of_le_one_right hb.1 (by linarith)
    have h2 : T.defect y ≤ T.S.R M y - T.A y :=
      mul_le_of_le_one_left (sub_nonneg.mpr hb.2) (hb.2.trans hr)
    have hc := abs_le.mp (cosine_abs_le (x 0))
    change 0 ≤ T.A y + T.defect y * cosine (x 0) ∧ _ ≤ T.S.R M y
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hc.1 hd,
      mul_le_mul_of_nonneg_left hc.2 hd]
  cov := by
    rw [Scheme.lift_B, ← T.cov]
    have hx : Continuous (fun x : Tor (T.S.n+1) ↦ T.S.R M (Fin.tail x) *
        (T.A (Fin.tail x) + T.defect (Fin.tail x) * cosine (x 0))) := by
      have := T.S.cont M
      have := T.ca
      fun_prop
    rw [integral_pi_cons_rev _ hx]
    apply integral_congr_ae
    filter_upwards [] with y
    simp only [Fin.tail_cons,Fin.cons_zero,integral_const_mul,integral_cosine_linear]
  spec := by
    have h := (T.ta.mul ((T.S.trig M).sub T.ta)).perturb T.S.tag M
    have g := (T.spec.lift (M := M)).sub h
    simpa only [Scheme.lift,defect,sub_add_eq_sub_sub] using g

theorem finish_E (T : Trial p M) :
    T.finish.E = T.S.E + (sqMass T.A - (1-p)^2*T.S.B) := by
  unfold Scheme.E
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have he : coeff p T.finish.R i = coeff p T.S.R i := by
      funext x
      simp [coeff,centered,finish,show i ≠ M by omega,show i ≠ M+1 by omega]
    rw [he]
    rfl
  · have hz (x : Tor T.S.n) : coeff p T.finish.R M x ^ 2 =
        T.A x ^ 2 + (1-p)^2 * T.S.R M x ^ 2 - 2*(1-p) * (T.S.R M x * T.A x) := by
      simp [coeff,centered,finish]
      ring
    have ha := T.ca
    have hr := T.S.cont M
    change (∫ x : Tor T.S.n, coeff p T.finish.R M x ^ 2) = _
    simp_rw [hz]
    rw [integral_sub,integral_add,integral_const_mul, integral_const_mul,T.cov]
    · unfold sqMass Scheme.B sqMass
      ring
    all_goals apply integrable_cont; fun_prop

theorem defect_mean (T : Trial p M) :
    (∫ x, T.defect x) = (1-p)*T.S.B - sqMass T.A := by
  have h (x) : T.defect x = T.S.R M x*T.A x - T.A x^2 := by unfold defect; ring
  simp_rw [h]
  rw [integral_sub, T.cov]
  · rfl
  · exact integrable_cont ((T.S.cont M).mul T.ca)
  · exact integrable_cont (T.ca.pow 2)

theorem sq_le (T : Trial p M) : sqMass T.A ≤ (1-p)*T.S.B := by
  apply sub_nonneg.mp
  rw [← T.defect_mean]
  exact integral_nonneg fun x ↦ mul_nonneg (T.bounds x).1 (sub_nonneg.mpr (T.bounds x).2)

theorem sq_le_one (T : Trial p M) : sqMass T.A ≤ 1 := by
  calc
    _ ≤ ∫ _ : Tor T.S.n, (1:ℝ) := by
      apply integral_mono (integrable_cont (T.ca.pow 2)) (integrable_const _)
      intro y
      have h : T.A y ≤ 1 := (T.bounds y).2.trans (((T.S.dec y).2.1 M).2)
      simpa using pow_le_one₀ (T.bounds y).1 h (n := 2)
    _ = 1 := by simp

lemma jensen_square {f : Tor n → ℝ} (hf : Continuous f) :
    (∫ x, f x)^2 ≤ sqMass f := by
  let a := ∫ x, f x
  have h0 : (0:ℝ) ≤ ∫ x, (f x-a)^2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h (x) : (f x-a)^2 = f x^2 - 2*a*f x + a^2 := by ring
  simp_rw [h] at h0
  rw [integral_add, integral_sub, integral_const_mul, integral_const] at h0
  · simp only [probReal_univ,smul_eq_mul,one_mul] at h0
    unfold sqMass
    dsimp [a] at h0
    nlinarith
  all_goals apply integrable_cont; fun_prop

theorem gain (T : Trial p M) :
    sqMass T.A + ((1-p)*T.S.B - sqMass T.A)^2/2 ≤ sqMass T.advance.A := by
  have hc := T.ca
  have hg : sqMass T.advance.A = sqMass T.A + sqMass T.defect / 2 := by
    unfold sqMass
    let F := fun x : Tor (T.S.n+1) ↦ T.A (Fin.tail x) + T.defect (Fin.tail x) * cosine (x 0)
    have cf : Continuous F := T.advance.ca
    change (∫ x, (F x)^2) = _
    rw [integral_pi_cons_rev (fun x ↦ F x ^ 2) (by fun_prop)]
    simp only [F, Fin.tail_cons, Fin.cons_zero, integral_cosine_square]
    rw [integral_add,integral_div]
    · exact integrable_cont (hc.pow 2)
    · exact integrable_cont ((T.cont_defect.pow 2).div_const 2)
  rw [hg, ← T.defect_mean]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (jensen_square T.cont_defect) (by norm_num))

/-- A finite number of fresh coordinates makes the mixed moment of
the two new pieces as small as desired. -/
theorem polarize (T : Trial p M) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Trial p M, U.S.E = T.S.E ∧ U.S.B = T.S.B ∧
        (1-p)*U.S.B - sqMass U.A ≤ ε := by
  by_contra! h
  have grow (j : ℕ) : ∃ U : Trial p M, U.S.E = T.S.E ∧ U.S.B = T.S.B ∧
      j * (ε^2/2) ≤ sqMass U.A := by
    induction j with
    | zero =>
      refine ⟨T,rfl,rfl,?_⟩
      simp only [Nat.cast_zero,zero_mul]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    | succ j ih =>
      obtain ⟨U,he,hb,hs⟩ := ih
      have hd := h U he hb
      refine ⟨U.advance, U.S.lift_E.trans he, U.S.lift_B.trans hb, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add hs (div_le_div_of_nonneg_right (pow_le_pow_left₀ hε.le hd.le 2)
        (by norm_num))).trans U.gain
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(ε^2/2))
  obtain ⟨U,_,_,hu⟩ := grow j
  exact (not_lt.mpr (hu.trans U.sq_le_one)) ((div_lt_iff₀ (by positivity : 0 < ε^2/2)).mp hj)

end Trial

lemma scheme_exists (hp : 0 < p) (hp' : p < 1) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ S : Scheme p M, S.B ≤ (1-p)^M ∧
      1-p - M*(2*ε) ≤ S.E + (1-p)*S.B ∧ S.E + (1-p)*S.B ≤ 1-p := by
  induction M with
  | zero =>
    refine ⟨Scheme.zero p,?_⟩
    have hB : (Scheme.zero p).B = 1 := by
      change (∫ _ : Tor 0, (1:ℝ)^2) = 1
      simp [integral_const]
    rw [hB]
    simp [Scheme.E]
  | succ M ih =>
    obtain ⟨S,hb,hl,hu⟩ := ih
    obtain ⟨T,he,hb',hf⟩ := (Trial.start S hp hp').polarize hε
    change T.S.E = S.E at he
    change T.S.B = S.B at hb'
    have h1 := T.sq_le
    rw [hb'] at h1 hf
    have hB : T.finish.B = sqMass T.A := by simp [Scheme.B,Trial.finish]
    refine ⟨T.finish,?_⟩
    rw [hB,T.finish_E,hb',he,pow_succ',Nat.cast_succ]
    refine ⟨h1.trans (mul_le_mul_of_nonneg_left hb (by linarith)),?_,?_⟩
    · have h := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2-p by linarith)
      nlinarith [mul_pos hp hε]
    · nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2-p by linarith)]

/-- M is chosen after the requested precision, independently of the tower.
The upper bound on M p² controls the worst possible coefficient loss at
a single sampled point. -/
theorem choose_parameters {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/20) :
    ∃ (M : ℕ) (p : ℝ), 0 < M ∧ 0 < p ∧ p ≤ δ ∧ M*p^2 ≤ δ ∧ (1-p)^M ≤ δ := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1/δ^3)
  have hM' : 0 < (M:ℝ) := lt_trans (by positivity) hM
  let p : ℝ := 1/δ/M
  have hp : 0 < p := by unfold p; positivity
  have hpm : (M:ℝ)*p = 1/δ := by dsimp [p]; field_simp
  have hp2 : p ≤ δ^2 := by
    unfold p
    rw [div_le_iff₀ hM']
    have hh := (div_lt_iff₀ (by positivity : 0 < δ^3)).mp hM
    rw [div_le_iff₀ hδ]
    linarith
  have hpd : p ≤ δ := hp2.trans (by nlinarith)
  refine ⟨M,p,by exact_mod_cast hM',hp,hpd,?_,?_⟩
  · rw [sq,← mul_assoc,hpm,one_div,inv_mul_le_iff₀ hδ]
    nlinarith
  have h0 : 0 ≤ 1-p := by linarith
  have hv : 1/δ ≤ (1+p)^M := by
    have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ p by linarith) M
    linarith
  calc
    _ = δ * (1/δ) * (1-p)^M := by field_simp
    _ ≤ δ * (1+p)^M * (1-p)^M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hδ.le) (pow_nonneg h0 _)
    _ = δ * ((1+p)*(1-p))^M := by rw [mul_pow,← mul_assoc]
    _ ≤ δ := mul_le_of_le_one_right hδ.le
      (pow_le_one₀ (mul_nonneg (by linarith) h0) (by nlinarith))

theorem input_exists {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/20) :
    ∃ (M : ℕ) (p : ℝ) (S : Scheme p M), 0 < M ∧ 0 < p ∧ p ≤ δ ∧ M*p^2 ≤ δ ∧
      1-3*δ ≤ S.E ∧ S.E ≤ 1 := by
  obtain ⟨M,p,hm,hp,hpd,hmp,ht⟩ := choose_parameters hδ hd
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  obtain ⟨S,hb,hl,hu⟩ := scheme_exists hp (by linarith) (show 0 < δ/(2*M) by positivity) M
  rw [show (M:ℝ)*(2*(δ/(2*M))) = δ by field_simp] at hl
  have hB : 0 ≤ S.B := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨M,p,S,hm,hp,hpd,hmp,?_,?_⟩
  · nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ 1-p by linarith) hB]

end RankOne
