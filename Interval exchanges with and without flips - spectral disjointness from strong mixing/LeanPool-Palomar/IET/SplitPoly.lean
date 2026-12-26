module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # The universal left and right changes of frames

Use two independent generic square matrices. The open locus on which
both are invertible is dense, and translations from either side act by
automorphisms of the polynomial and fraction fields.
-/

@[expose] public section
noncomputable section
namespace IET.Split.Frames

open MvPolynomial
variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Field K]

abbrev Index (ι κ : Type*) := (ι × ι) ⊕ (κ × κ)
abbrev Poly (ι κ K : Type*) [Field K] := MvPolynomial (Index ι κ) K

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
def pair {R : Type*} (A : Matrix ι ι R) (B : Matrix κ κ R) : Index ι κ → R
  | .inl (i,j) => A i j
  | .inr (i,j) => B i j

def one (ι κ K : Type*) [Field K] : Matrix ι ι (Poly ι κ K) :=
  Matrix.of fun i j => X (.inl (i,j))

def two (ι κ K : Type*) [Field K] : Matrix κ κ (Poly ι κ K) :=
  Matrix.of fun i j => X (.inr (i,j))

abbrev ev (A : Matrix ι ι K) (B : Matrix κ κ K) : Poly ι κ K →+* K := eval (pair A B)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem evone (A : Matrix ι ι K) (B : Matrix κ κ K) :
    (one ι κ K).map (ev A B) = A := by ext; simp [ev,one,pair]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem evtwo (A : Matrix ι ι K) (B : Matrix κ κ K) :
    (two ι κ K).map (ev A B) = B := by ext; simp [ev,two,pair]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem ext_poly [Infinite K] {p q : Poly ι κ K} (h : ∀ A B, ev A B p = ev A B q) :
    p = q := by
  apply MvPolynomial.funext
  intro a
  let A := Matrix.of fun i j => a (.inl (i,j))
  let B := Matrix.of fun i j => a (.inr (i,j))
  have he : pair A B = a := by funext i; cases i <;> rfl
  rw [← he]
  exact h A B

def prodDet (ι κ K : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Field K] := (one ι κ K).det * (two ι κ K).det

@[simp] theorem evprod (A : Matrix ι ι K) (B : Matrix κ κ K) :
    ev A B (prodDet ι κ K) = A.det * B.det := by
  rw [prodDet,map_mul,RingHom.map_det,RingHom.map_det,RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply,evone,evtwo]

theorem detne : prodDet ι κ K ≠ 0 := by
  intro he
  have hz := evprod (1 : Matrix ι ι K) (1 : Matrix κ κ K)
  simp [he] at hz

theorem ext_units [Infinite K] {p q : Poly ι κ K}
    (h : ∀ A B, IsUnit A.det → IsUnit B.det → ev A B p = ev A B q) : p = q := by
  apply mul_left_cancel₀ (detne (ι := ι) (κ := κ))
  apply ext_poly
  intro A B
  rw [map_mul,map_mul,evprod]
  by_cases ha : A.det = 0
  · rw [ha,zero_mul,zero_mul,zero_mul]
  by_cases hb : B.det = 0
  · rw [hb,mul_zero,zero_mul,zero_mul]
  rw [h A B (isUnit_iff_ne_zero.mpr ha) (isUnit_iff_ne_zero.mpr hb)]

def sub (A : Matrix ι ι K) (B : Matrix κ κ K) (C' : Matrix ι ι K) (D : Matrix κ κ K) :
    Poly ι κ K →+* Poly ι κ K :=
  aeval (pair (A.map C * one ι κ K * C'.map C) (B.map C * two ι κ K * D.map C)) |>.toRingHom

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem subone (A : Matrix ι ι K) (B : Matrix κ κ K)
    (C' : Matrix ι ι K) (D : Matrix κ κ K) :
    (one ι κ K).map (sub A B C' D) = A.map C * one ι κ K * C'.map C := by
  ext i j
  simp [one,sub,pair]

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem subtwo (A : Matrix ι ι K) (B : Matrix κ κ K)
    (C' : Matrix ι ι K) (D : Matrix κ κ K) :
    (two ι κ K).map (sub A B C' D) = B.map C * two ι κ K * D.map C := by
  ext i j
  simp [two,sub,pair]

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem subconst (A : Matrix ι ι K) (B : Matrix κ κ K)
    (C' : Matrix ι ι K) (D : Matrix κ κ K) (c : K) :
    sub A B C' D (C c) = C c := aeval_C _ _

omit [DecidableEq ι] [DecidableEq κ] in
theorem sub_eval (A : Matrix ι ι K) (B : Matrix κ κ K)
    (C' : Matrix ι ι K) (D : Matrix κ κ K) (U : Matrix ι ι K) (V : Matrix κ κ K)
    (p : Poly ι κ K) : ev U V (sub A B C' D p) = ev (A * U * C') (B * V * D) p := by
  have hc (T : Matrix ι ι K) : (T.map (C (σ := Index ι κ))).map (ev U V) = T := by
    ext; simp [ev]
  have hd (T : Matrix κ κ K) : (T.map (C (σ := Index ι κ))).map (ev U V) = T := by
    ext; simp [ev]
  suffices (ev U V).comp (sub A B C' D) = ev (A * U * C') (B * V * D) from
    DFunLike.congr_fun this p
  ext z
  · simp [ev]
  rcases z with (⟨i,j⟩|⟨i,j⟩)
  · change ((one ι κ K).map (sub A B C' D)).map (ev U V) i j =
      ((one ι κ K).map (ev (A * U * C') (B * V * D))) i j
    rw [subone,Matrix.map_mul,Matrix.map_mul,hc,hc,evone,evone]
  · change ((two ι κ K).map (sub A B C' D)).map (ev U V) i j =
      ((two ι κ K).map (ev (A * U * C') (B * V * D))) i j
    rw [subtwo,Matrix.map_mul,Matrix.map_mul,hd,hd,evtwo,evtwo]

theorem poly_equiv [Infinite K] (A : Matrix ι ι K) (B : Matrix κ κ K)
    (C' : Matrix ι ι K) (D : Matrix κ κ K)
    (hA : IsUnit A.det) (hB : IsUnit B.det) (hC : IsUnit C'.det) (hD : IsUnit D.det) :
    ∃ τ : Poly ι κ K ≃+* Poly ι κ K, ∀ p, τ p = sub A B C' D p := by
  let f := sub A B C' D
  let g := sub A⁻¹ B⁻¹ C'⁻¹ D⁻¹
  have hgf : Function.LeftInverse g f := by
    intro p
    apply ext_poly
    intro U V
    unfold f g
    rw [sub_eval,sub_eval,← Matrix.mul_assoc A,← Matrix.mul_assoc B,
      A.mul_nonsing_inv_cancel_left U hA,B.mul_nonsing_inv_cancel_left V hB,
      C'.nonsing_inv_mul_cancel_right U hC,D.nonsing_inv_mul_cancel_right V hD]
  have hfg : Function.RightInverse g f := by
    intro p
    apply ext_poly
    intro U V
    unfold f g
    rw [sub_eval,sub_eval,← Matrix.mul_assoc A⁻¹,← Matrix.mul_assoc B⁻¹,
      A.nonsing_inv_mul_cancel_left U hA,B.nonsing_inv_mul_cancel_left V hB,
      C'.mul_nonsing_inv_cancel_right U hC,D.mul_nonsing_inv_cancel_right V hD]
  exact ⟨{ f with invFun := g, left_inv := hgf, right_inv := hfg },fun _ => rfl⟩


theorem fixed_poly [Infinite K] (p q : Poly ι κ K) (hq : q ≠ 0)
    (h : ∀ (A : Matrix ι ι K) (B : Matrix κ κ K), IsUnit A.det → IsUnit B.det →
      sub A B 1 1 p * q = p * sub A B 1 1 q) : ∃ c : K, p = C c * q := by
  obtain ⟨U,V,hu,hv,hn⟩ : ∃ (U : Matrix ι ι K) (V : Matrix κ κ K),
      IsUnit U.det ∧ IsUnit V.det ∧ ev U V q ≠ 0 := by
    by_contra! he
    exact hq (ext_units fun U V hu hv => (he U V hu hv).trans (map_zero _).symm)
  refine ⟨ev U V p / ev U V q,ext_units ?_⟩
  intro A B ha hb
  have h1 : IsUnit (A * U⁻¹).det := by
    rw [Matrix.det_mul]
    exact ha.mul (U.isUnit_nonsing_inv_det hu)
  have h2 : IsUnit (B * V⁻¹).det := by
    rw [Matrix.det_mul]
    exact hb.mul (V.isUnit_nonsing_inv_det hv)
  have he := congrArg (ev U V) (h _ _ h1 h2)
  rw [map_mul,map_mul,sub_eval,sub_eval,U.nonsing_inv_mul_cancel_right A hu,
    V.nonsing_inv_mul_cancel_right B hv,Matrix.mul_one,Matrix.mul_one] at he
  rw [map_mul,show ∀ c, ev A B (C c) = c from fun _ => eval_C _,div_mul_eq_mul_div,eq_div_iff hn]
  exact he

end IET.Split.Frames
end
