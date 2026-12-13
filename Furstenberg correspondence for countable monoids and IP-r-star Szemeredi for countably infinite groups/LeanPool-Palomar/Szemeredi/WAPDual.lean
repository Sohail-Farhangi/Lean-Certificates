module

public import Szemeredi.WAP
public import Szemeredi.WalkWeights

/-! # Decomposing real bounded linear functionals into differences of means -/
@[expose] public section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace Szemeredi.Amenable

variable (S : Type*) [Monoid S] [TopologicalSpace S]

abbrev Pair := (S →ᵇ ℝ) × (S →ᵇ ℝ)

def pairCone : PointedCone ℝ (Pair S) where
  carrier := {x | (∀ s, 0 ≤ x.1 s) ∧ ∀ s, 0 ≤ x.2 s}
  zero_mem' := ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨fun s => add_nonneg (a s) (c s),fun s => add_nonneg (b s) (d s)⟩
  smul_mem' := by
    rintro ⟨r,hr⟩ x ⟨a,b⟩
    exact ⟨fun s => mul_nonneg hr (a s),fun s => mul_nonneg hr (b s)⟩

def constantSum : Submodule ℝ (Pair S) where
  carrier := {x | ∀ s, x.1 s + x.2 s = x.1 1 + x.2 1}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro x y hx hy s
    change x.1 s + y.1 s + (x.2 s + y.2 s) = x.1 1 + y.1 1 + (x.2 1 + y.2 1)
    linarith [hx s,hy s]
  smul_mem' := by
    intro c x hx s
    change c * x.1 s + c * x.2 s = c * x.1 1 + c * x.2 1
    rw [← mul_add,hx, mul_add]

variable {S}

def pairValue (L : (S →ᵇ ℝ) →L[ℝ] ℝ) : Pair S →ₗ[ℝ] ℝ where
  toFun x := L x.1 + (‖L‖+1) * (x.1 1+x.2 1)
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_apply,map_add]; ring
  map_smul' r x := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_apply,map_smul,RingHom.id_apply,smul_eq_mul]
    ring

theorem norm_bound (L : (S →ᵇ ℝ) →L[ℝ] ℝ) {f : S →ᵇ ℝ} {b : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ b) :
    -(‖L‖ * b) ≤ L f := by
  have h : ‖f‖ ≤ b := (BoundedContinuousFunction.norm_le ((hf 1).trans (hb 1))).mpr
    (fun x => by rw [Real.norm_of_nonneg (hf x)]; exact hb x)
  have hh := (L.le_opNorm f).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [Real.norm_eq_abs] at hh
  exact (abs_le.mp hh).1

omit [Monoid S] in
theorem mean_of_positive (P : (S →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hp : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ P f) (hn : 0 < P 1) :
    ∃ m : Mean S, ∀ f, P f = P 1 * m.M f := by
  refine ⟨⟨(P 1)⁻¹ • P,?_,?_⟩,?_⟩
  · exact inv_mul_cancel₀ hn.ne'
  · intro f g h
    have h' := hp (g-f) (fun x => sub_nonneg.mpr (h x))
    rw [map_sub] at h'
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h') (inv_nonneg.mpr hn.le)
  intro f
  exact (mul_inv_cancel_left₀ hn.ne' (P f)).symm

/-- A positive extension on pairs whose sum is constant gives the
difference decomposition with strictly positive coefficients. -/
theorem dual_means (L : (S →ᵇ ℝ) →L[ℝ] ℝ) :
    ∃ (a b : ℝ) (m n : Mean S), ∀ f, L f = a * m.M f - b * n.M f := by
  let e := (pairValue L).toPMap (constantSum S)
  have hpos : ∀ v : e.domain, (v : Pair S) ∈ pairCone S → 0 ≤ e v := by
    rintro v ⟨h₁,h₂⟩
    let b := v.val.1 1 + v.val.2 1
    have hb : 0 ≤ b := add_nonneg (h₁ 1) (h₂ 1)
    have hc : ∀ x, v.val.1 x + v.val.2 x = b := v.prop
    have h := norm_bound L h₁ (b := b) (fun x => by linarith [h₂ x,hc x])
    change 0 ≤ L v.val.1 + (‖L‖+1)*b
    linarith
  have hd : ∀ y : Pair S, ∃ v : e.domain, (v : Pair S) + y ∈ pairCone S := by
    intro y
    refine ⟨⟨(BoundedContinuousFunction.const S ‖y.1‖,BoundedContinuousFunction.const S ‖y.2‖),
      fun _ => rfl⟩,?_,?_⟩
    · intro x
      change 0 ≤ ‖y.1‖ + y.1 x
      have h := y.1.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at h
      linarith [(abs_le.mp h).1]
    intro x
    change 0 ≤ ‖y.2‖ + y.2 x
    have h := y.2.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1]
  obtain ⟨P,he,hP⟩ := riesz_extension (pairCone S) e hpos hd
  let A := P.comp (LinearMap.inl ℝ (S →ᵇ ℝ) (S →ᵇ ℝ))
  let B := P.comp (LinearMap.inr ℝ (S →ᵇ ℝ) (S →ᵇ ℝ))
  have ha : 0 < A 1 := by
    change 0 < P (1,0)
    rw [he ⟨(1,0),fun _ => rfl⟩]
    change 0 < L 1 + (‖L‖+1) * (1+0)
    linarith [norm_bound L (f := 1) (fun _ => zero_le_one) (b := 1) (fun _ => le_rfl)]
  have hb : 0 < B 1 := by
    change 0 < P (0,1)
    rw [he ⟨(0,1),fun _ => rfl⟩]
    change 0 < L 0 + (‖L‖+1) * (0+1)
    rw [map_zero]
    positivity
  obtain ⟨m,hm⟩ := mean_of_positive A (fun f hf => hP (f,0) ⟨hf,fun _ => le_rfl⟩) ha
  obtain ⟨n,hn⟩ := mean_of_positive B (fun f hf => hP (0,f) ⟨fun _ => le_rfl,hf⟩) hb
  refine ⟨A 1,B 1,m,n,fun f => ?_⟩
  rw [← hm,← hn]
  change L f = P (f,0) - P (0,f)
  rw [← map_sub,show ((f,0) : Pair S) - (0,f) = (f,-f) by simp]
  have h : (f,-f) ∈ constantSum S := by
    intro x
    simp
  rw [he ⟨_,h⟩]
  change L f = L f + (‖L‖+1) * (f 1 + -f 1)
  simp

end Szemeredi.Amenable
