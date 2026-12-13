module

public import Szemeredi.WalkVariance
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Real bounded measurable inputs in the stationary correlation lemma -/
@[expose] public section
noncomputable section
open Set MeasureTheory Szemeredi.Amenable
open scoped BoundedContinuousFunction
namespace Szemeredi.Walk

structure Observable (X : Type*) [MeasurableSpace X] where
  f : X → ℝ
  meas : Measurable f
  C : ℝ
  bound : ∀ x, ‖f x‖ ≤ C

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Observable

def pull (u : Observable X) {f : Y → X} (hf : Measurable f) : Observable Y :=
  ⟨u.f ∘ f,u.meas.comp hf,u.C,fun y => u.bound (f y)⟩

def mul (u v : Observable X) : Observable X :=
  ⟨fun x => u.f x * v.f x,u.meas.mul v.meas,u.C*v.C,fun x => by
    rw [norm_mul]
    exact mul_le_mul (u.bound x) (v.bound x) (norm_nonneg _) ((norm_nonneg _).trans (u.bound x))⟩

def product {I : Type*} [Fintype I] (u : I → Observable X) : Observable X :=
  ⟨fun x => ∏ i, (u i).f x, Finset.measurable_prod _ (fun i _ => (u i).meas),
    ∏ i, (u i).C,fun x => by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (u i).bound x)⟩

theorem integrable (μ : Measure X) [IsFiniteMeasure μ] (u : Observable X) :
    Integrable u.f μ :=
  Integrable.of_bound u.meas.aestronglyMeasurable u.C (Filter.Eventually.of_forall u.bound)

theorem integral_bound (μ : Measure X) [IsProbabilityMeasure μ] (u : Observable X) :
    ‖∫ x, u.f x ∂μ‖ ≤ u.C := by
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall u.bound))

theorem square (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ}
    (z : Observable X) (u : Fin n → Observable X) (t : Fin n → ℝ) :
    2 * ∑ i, t i * (∫ x, z.f x * (u i).f x ∂μ) -
      ∑ i, ∑ j, t i * t j * (∫ x, (u i).f x * (u j).f x ∂μ) ≤ ∫ x, z.f x * z.f x ∂μ := by
  let f := fun (i : Fin n) x => t i * (z.f x * (u i).f x)
  let g := fun (i j : Fin n) x => t i * t j * ((u i).f x * (u j).f x)
  have hf (i) : Integrable (f i) μ := ((z.mul (u i)).integrable μ).const_mul _
  have hg (i j) : Integrable (g i j) μ := (((u i).mul (u j)).integrable μ).const_mul _
  have hs (i) : Integrable (fun x => ∑ j, g i j x) μ :=
    integrable_finsetSum _ (fun j _ => hg i j)
  have hfi := integrable_finsetSum Finset.univ (fun i _ => hf i)
  have hgi := integrable_finsetSum Finset.univ (fun i _ => hs i)
  have h (x) : 2 * ∑ i, f i x - ∑ i, ∑ j, g i j x ≤ z.f x * z.f x := by
    let v i := t i * (u i).f x
    have ef (i) : f i x = z.f x * v i := by unfold f v; ring
    have eg (i j) : g i j x = v i * v j := by unfold g v; ring
    simp_rw [eg,ef,← Finset.mul_sum,← Finset.sum_mul]
    nlinarith [sq_nonneg (z.f x - ∑ i, v i)]
  have hi := integral_mono ((hfi.const_mul 2).sub hgi) ((z.mul z).integrable μ) h
  rw [integral_sub' (hfi.const_mul 2) hgi,integral_const_mul,
    integral_finsetSum _ (fun i _ => hf i),integral_finsetSum _ (fun i _ => hs i)] at hi
  simp_rw [show ∀ i, (∫ x, ∑ j, g i j x ∂μ) = ∑ j, ∫ x, g i j x ∂μ from
    fun i => integral_finsetSum _ (fun j _ => hg i j)] at hi
  simpa only [f,g,integral_const_mul,mul] using hi

end Observable

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] {k : ℕ}

def raw (P : PSystem k G X) (u : Fin (k+1) → Observable X) (g : G) : Observable X :=
  Observable.product fun i => (u i).pull (P.mp (prefixMap i g)).measurable

def correlation (P : PSystem k G X) (u : Fin (k+1) → Observable X) : G →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun g => ∫ x, (raw P u g).f x ∂P.μ)
    ((∏ i, (u i).C) + ∏ i, (u i).C) (fun a b => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add ((raw P u a).integral_bound _)
        ((raw P u b).integral_bound _)))

theorem correlation_apply (P : PSystem k G X) (u : Fin (k+1) → Observable X) (g : G) :
    correlation P u g = ∫ x, ∏ i, (u i).f (P.T (prefixMap i g) x) ∂P.μ := rfl

def dropAxis (P : PSystem (k+1) G X) : PSystem k G X where
  μ := P.μ
  prob := P.prob
  T b := P.T (Fin.cons 1 b)
  one x := by
    have e : Fin.cons (α := fun _ : Fin (k+1) => G) 1 (1 : Fin k → G) = 1 := by
      funext i; cases i using Fin.cases <;> simp
    rw [e,P.one]
  mul a b x := by
    have e : Fin.cons (α := fun _ : Fin (k+1) => G) 1 (a*b) =
        Fin.cons 1 a * Fin.cons 1 b := by
      funext i; cases i using Fin.cases <;> simp
    rw [e,P.mul]
  mp b := P.mp _

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem split_prefix (j : Fin (k+1)) (a g : G) :
    prefixMap j.succ (a*g) = prefixMap j.succ a *
      Fin.cons (α := fun _ : Fin (k+1) => G) 1 (prefixMap j g) *
      Fin.cons g (1 : Fin k → G) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [prefixMap]
  | succ i => by_cases e : i.val < j.val <;> simp [prefixMap,e]

def tailProduct (P : PSystem (k+1) G X) (u : Fin (k+2) → Observable X) (g : G) : Observable X :=
  Observable.product fun i : Fin (k+1) => (u i.succ).pull (P.mp (prefixMap i.succ g)).measurable

def kernelInputs (P : PSystem (k+1) G X) (u : Fin (k+2) → Observable X) (a b : G)
    (i : Fin (k+1)) : Observable X :=
  ((u i.succ).pull (P.mp (prefixMap i.succ a)).measurable).mul
    ((u i.succ).pull (P.mp (prefixMap i.succ b)).measurable)

theorem correlation_tail (P : PSystem (k+1) G X) (u : Fin (k+2) → Observable X) (g : G) :
    correlation P u g = ∫ x, (u 0).f x * (tailProduct P u g).f x ∂P.μ := by
  have hz : prefixMap (0 : Fin (k+2)) g = 1 := by ext; simp [prefixMap]
  rw [correlation_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Fin.prod_univ_succ,hz,P.one]
  rfl

theorem kernel_correlation (P : PSystem (k+1) G X) (u : Fin (k+2) → Observable X) (a b g : G) :
    correlation (dropAxis P) (kernelInputs P u a b) g =
      ∫ x, (tailProduct P u (a*g)).f x * (tailProduct P u (b*g)).f x ∂P.μ := by
  let t : Fin (k+1) → G := Fin.cons g 1
  let f := raw (dropAxis P) (kernelInputs P u a b) g
  have he (x) : f.f (P.T t x) =
      (tailProduct P u (a*g)).f x * (tailProduct P u (b*g)).f x := by
    simp only [f,raw,kernelInputs,Observable.product,Observable.pull,Observable.mul,
      tailProduct,Function.comp_apply,dropAxis,Finset.prod_mul_distrib,t,split_prefix,P.mul]
  simp_rw [← he]
  rw [← integral_map (P.mp t).measurable.aemeasurable f.meas.aestronglyMeasurable,(P.mp t).map_eq]
  rfl

variable {p : Weight G} {m : Mean G}

/-- Invariance of the stationary mean on correlations, without any restriction
on the signs or ranges of the bounded measurable inputs. -/
theorem StationaryFor.correlation_invariant (hm : StationaryFor p m) (P : PSystem k G X)
    (u : Fin (k+1) → Observable X) (h : G) :
    m.M (left h (correlation P u)) = m.M (correlation P u) := by
  induction k generalizing h with
  | zero =>
    apply congrArg m.M
    ext g
    rw [left_apply,correlation_apply,correlation_apply]
    simp_rw [show ∀ i : Fin 1, prefixMap i (h*g) = prefixMap i g from
      fun i => Subsingleton.elim _ _]
  | succ k ih =>
    let c := correlation P u
    let L := fun a b => correlation (dropAxis P) (kernelInputs P u a b)
    have hs (a b w) : m.M (left w (L a b)) = m.M (L a b) := ih _ _ _
    have hK (a b w) : m.M (L (a*w) (b*w)) = m.M (L a b) := by
      refine Eq.trans ?_ (hs a b w)
      apply congrArg m.M
      ext g
      simp only [L,left_apply,kernel_correlation,mul_assoc]
    let C := ∫ x, (u 0).f x * (u 0).f x ∂P.μ
    refine hm.coefficient c L hK hs (C := C) ?_ h
    intro n a t
    let W := (2 : ℝ) • (∑ i, t i • left (a i) c) -
      ∑ i, ∑ j, (t i*t j) • L (a i) (a j)
    have hW (g : G) : W g ≤ (BoundedContinuousFunction.const G C) g := by
      simp only [W,sub_apply,smul_apply,sum_apply,smul_eq_mul,left_apply,c,L,
        correlation_tail,kernel_correlation]
      exact Observable.square P.μ (u 0) (fun i => tailProduct P u (a i * g)) t
    have he : m.M W ≤ C := (m.mono _ _ hW).trans (m.const_value C).le
    simpa only [W,energy,map_sub,map_sum,map_smul,smul_eq_mul] using he

/-- Lemma 3.5 in unbundled notation. -/
theorem StationaryFor.bounded (hm : StationaryFor p m) (P : PSystem k G X)
    (f : Fin (k+1) → X → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) (c : G →ᵇ ℝ)
    (hc : ∀ g, c g = ∫ x, ∏ i, f i (P.T (prefixMap i g) x) ∂P.μ) (h : G) :
    m.M (left h c) = m.M c := by
  choose C hC using hb
  let u : Fin (k+1) → Observable X := fun i =>
    ⟨f i,hf i,C i,fun x => by rw [Real.norm_eq_abs]; exact hC i x⟩
  have he : c = correlation P u := by ext g; exact hc g
  rw [he]
  exact hm.correlation_invariant P u h

end Szemeredi.Walk
