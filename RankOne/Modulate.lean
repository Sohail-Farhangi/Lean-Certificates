/-
Portions adapted from OpenAI, openai/math, lean/OAI/Analysis/Littlewood,
revision 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0.
Adapted to carry integer labels through the approximation and sampling.
-/
module

public import OAI.Analysis.Littlewood.Spreading
public import RankOne.Labels
public import RankOne.Round

/-!
# One perturbation for all labels

Translate the input to every labeled polynomial by the same point of
the torus. A common nonnegative cutoff preserves the simultaneous
approximation by centered mass drops. The structure LabelData records
the extra frequency and curvature estimates required for sampling.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open OAI.AsymptoticallyMinimalLittlewood
open OAI.AsymptoticallyMinimalLittlewood.Auxiliary
open scoped BigOperators Topology ContDiff ComplexConjugate
open MeasureTheory Filter Finset UnitAddTorus Complex QuadraticTail Spreading

universe uJ
def liftX {J : Type uJ} (z : J → UnitAddCircle) (j : J) : ℝ :=
  AddCircle.equivIoc 1 (-1/2) (z j)

def weight {J : Type uJ} [Fintype J] (g : ℝ → ℝ) (z : J → UnitAddCircle) : ℝ :=
  ∏ j, g (liftX z j)

/-- The same torus argument is used for every label. -/
def modulatedPoint {n : ℕ} {J : Type uJ} [Fintype J] (b : J → Fin n → ℝ)
    (B : ℝ) (y : Tor n) (z : J → UnitAddCircle) : Tor n :=
  y + fun k ↦ ((B/2*∑ j, b j k*liftX z j^2 : ℝ) : UnitAddCircle)

lemma modulated_value {n : ℕ} {J : Type uJ} [Fintype J]
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (f : Tor n → ℝ) (hc : ∀ y : Fin n → UnitAddCircle,
      (f y : ℂ) = (∑ s ∈ S, c s*mFourier s y)+
        conj (∑ s ∈ S, c s*mFourier s y))
    (g : ℝ → ℝ) (hg : ∀ x, 0≤g x ∧ g x≤1)
    (b : J → Fin n → ℝ) (B : ℝ) (y : Fin n → UnitAddCircle)
    (z : J → UnitAddCircle) :
    (∑ s∈S, c s*mFourier s y*∏ j, circleChirp (fun x ↦ (g x : ℂ))
      (B*rowForm s (b j)) (z j)) +
      conj (∑ s∈S, c s*mFourier s y*∏ j, circleChirp (fun x ↦ (g x : ℂ))
      (B*rowForm s (b j)) (z j)) =
        (↑(weight g z * f (modulatedPoint b B y z)) : ℂ) := by
  let x : J → ℝ := fun j ↦ AddCircle.equivIoc 1 (-1/2) (z j)
  let u : Fin n → UnitAddCircle := fun k ↦ ((B/2*∑ j, b j k*x j^2 : ℝ) : UnitAddCircle)
  let A : ℝ := ∏ j, g (x j)
  have hA0 : 0≤A := Finset.prod_nonneg (fun j _ ↦ (hg _).1)
  have hA1 : A≤1 := Finset.prod_le_one₀ (fun j _ ↦ (hg _).1) (fun j _ ↦ (hg _).2)
  have he : (∑ s∈S, c s*mFourier s y*∏ j, circleChirp (fun x ↦ (g x : ℂ))
      (B*rowForm s (b j)) (z j)) = (A : ℂ)*∑ s∈S, c s*mFourier s (y+u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hp : (∏ j, circleChirp (fun x ↦ (g x : ℂ)) (B*rowForm s (b j)) (z j)) =
        (A : ℂ)*mFourier s u := by
      change (∏ j, (g (x j) : ℂ)*phase (B*rowForm s (b j)) 0 (x j)) = _
      rw [Finset.prod_mul_distrib,phase_tensor_character]
      simp only [A,Complex.ofReal_prod,u]
    rw [hp,mFourier_add_point]
    ring
  rw [he,map_mul,conj_ofReal,← mul_add,← hc]
  rw [Complex.ofReal_mul]
  rfl

lemma spread_trunc_close {n : ℕ} {J : Type uJ} [Fintype J] [DecidableEq J]
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (f : Tor n → ℝ) (hc : ∀ y : Fin n → UnitAddCircle,
      (f y : ℂ) = (∑ s∈S, c s*mFourier s y)+conj (∑ s∈S, c s*mFourier s y))
    {g : ℝ → ℝ} (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hg : ∀ x, 0≤g x ∧ g x≤1) {α : ℝ} (hα0 : 0≤α) (hα : α<1/2)
    (hga : tsupport g ⊆ Set.Icc (-α) α)
    (b : J → Fin n → ℝ) (hb : ∀ s∈S, ∀ j, rowForm s (b j)≠0)
    {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ B : ℝ in atTop, ∀ y : Fin n → UnitAddCircle, ∀ z : J → UnitAddCircle,
      ‖(∑ s∈S, c s*mFourier s y*∏ j, rowTrunc (fun x ↦ (g x : ℂ)) B (rowForm s (b j)) (z j))+
        conj (∑ s∈S, c s*mFourier s y*∏ j, rowTrunc (fun x ↦ (g x : ℂ)) B (rowForm s (b j)) (z j)) -
        (↑(weight g z * f (modulatedPoint b B y z)) : ℂ)‖ ≤ δ := by
  classical
  have hsupp : tsupport (fun x ↦ (g x : ℂ)) = tsupport g := by
    unfold tsupport
    apply congrArg closure
    ext x
    change ((g x : ℂ)≠0) ↔ g x≠0
    exact Complex.ofReal_ne_zero
  have hgc' : HasCompactSupport (fun x ↦ (g x : ℂ)) := by simpa only [HasCompactSupport,hsupp] using hgc
  have hgs' : ContDiff ℝ ∞ (fun x ↦ (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hgs
  have hg' : ∀ x, ‖(g x : ℂ)‖≤1 := by intro x; simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hg x).1] using (hg x).2
  have hga' : tsupport (fun x ↦ (g x : ℂ)) ⊆ Set.Icc (-α) α := by
    simpa only [hsupp] using hga
  have hh (s : S) : ∃ C : ℝ, 0≤C ∧ ∀ B : ℝ, 1≤B → ∀ z : J → UnitAddCircle,
      ‖(∏ j, rowTrunc (fun x ↦ (g x : ℂ)) B (rowForm s.val (b j)) (z j))-
        (∏ j, circleChirp (fun x ↦ (g x : ℂ)) (B*rowForm s.val (b j)) (z j))‖≤C/B :=
    tensor_uniform_error hgc' hgs' hg' hα0 hα hga' (hb s.val s.property)
  choose C hC hE using hh
  let A : ℝ := ∑ s : S, ‖c s.val‖*C s
  have hlim : Tendsto (fun B : ℝ ↦ 2*A/B) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hlim.eventually (eventually_lt_nhds hδ),eventually_ge_atTop (1:ℝ)] with B hBδ hB
  intro y z
  let T : ℂ := ∑ s∈S, c s*mFourier s y*∏ j, rowTrunc (fun x ↦ (g x : ℂ)) B (rowForm s (b j)) (z j)
  let G : ℂ := ∑ s∈S, c s*mFourier s y*∏ j, circleChirp (fun x ↦ (g x : ℂ)) (B*rowForm s (b j)) (z j)
  have hTG : ‖T-G‖≤A/B := by
    dsimp [T,G]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ s∈S, ‖c s*mFourier s y*((∏ j, rowTrunc (fun x ↦ (g x : ℂ)) B (rowForm s (b j)) (z j))-
        (∏ j, circleChirp (fun x ↦ (g x : ℂ)) (B*rowForm s (b j)) (z j)))‖ := by
          simp only [mul_sub]; exact norm_sum_le _ _
      _ = ∑ s : S, ‖c s.val‖*‖(∏ j, rowTrunc (fun x ↦ (g x : ℂ)) B (rowForm s.val (b j)) (z j))-
        (∏ j, circleChirp (fun x ↦ (g x : ℂ)) (B*rowForm s.val (b j)) (z j))‖ := by
          simp only [norm_mul,mFourier_norm_apply,mul_one]
          exact (Finset.sum_attach _ _).symm
      _ ≤ ∑ s : S, ‖c s.val‖*(C s/B) := Finset.sum_le_sum (fun s _ ↦ mul_le_mul_of_nonneg_left (hE s B hB z) (norm_nonneg _))
      _ = A/B := by simp only [A,mul_div_assoc,Finset.sum_div]
  have hm := modulated_value S c f hc g hg b B y z
  change G+conj G = _ at hm
  rw [← hm]
  change ‖(T+conj T)-(G+conj G)‖ ≤ δ
  calc
    _ = ‖(T-G)+conj (T-G)‖ := by congr 1; simp only [map_sub]; ring
    _ ≤ ‖T-G‖+‖conj (T-G)‖ := norm_add_le _ _
    _ ≤ 2*A/B := by rw [norm_conj, mul_div_assoc]; linarith
    _ ≤ δ := hBδ.le

structure LabelData (M : ℕ) (p : ℝ) (I J : Type) [Fintype I] [Fintype J] (δ : ℝ) where
  frequency : I → J → ℤ
  coefficient : I → ℂ
  velocity : J → ℝ
  nonzero : ∀ i, frequency i ≠ 0
  nonparallel : ∀ i i', i≠i' → ∀ t : ℝ,
    ¬∀ j, (frequency i j : ℝ)=t*(frequency i' j : ℝ)
  label : I → ℕ
  label_lt : ∀ i, label i < M
  fit : ∀ y : J → UnitAddCircle, Fits M p δ (fun l ↦
    (∑ i, select label coefficient l i*mFourier (frequency i) y)+
      conj (∑ i, select label coefficient l i*mFourier (frequency i) y))
  energy : (1-3*δ)^2 ≤ 2*∑ i, ‖coefficient i‖^2
  curvature : ∀ i, (∑ j, (frequency i j : ℝ)*velocity j)≠0
  width : 2*∑ i, |∑ j, (frequency i j : ℝ)*velocity j| < 1
  size : ∀ i, ‖coefficient i‖^2 ≤ ((1+δ)^3/(1-δ))*
    |∑ j, (frequency i j : ℝ)*velocity j|

structure LabelPacket (M : ℕ) (p δ : ℝ) where
  I : Type
  J : Type
  fintypeI : Fintype I
  fintypeJ : Fintype J
  nonemptyI : Nonempty I
  data : @LabelData M p I J fintypeI fintypeJ δ

attribute [instance] LabelPacket.fintypeI LabelPacket.fintypeJ LabelPacket.nonemptyI

end RankOne
