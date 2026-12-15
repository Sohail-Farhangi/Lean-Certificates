module

public import NilBohr.ComponentsDefs

/-! # Products of rounded expressions near the arithmetic origin

The product of two rounded expressions has a signed linear expansion
on an arithmetic neighborhood. The omitted term is a product of two
errors tending to zero. Integrality makes the expansion exact there.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Arithmetic

open Filter
open scoped Topology

def Germ (x : ℕ → ℝ) : Prop := ∃ y, Span y ∧ x =ᶠ[arithmeticFilter] y

theorem Span.germ {x} (hx : Span x) : Germ x := ⟨x,hx,EventuallyEq.rfl⟩

theorem Germ.add {x y} (hx : Germ x) (hy : Germ y) : Germ (fun d => x d + y d) := by
  obtain ⟨z,hz,e⟩ := hx
  obtain ⟨w,hw,f⟩ := hy
  exact ⟨_,hz.add hw,e.add f⟩

theorem Germ.neg {x} (hx : Germ x) : Germ (fun d => -x d) := by
  obtain ⟨z,hz,e⟩ := hx
  exact ⟨_,hz.neg,e.neg⟩

theorem Germ.congr {x y} (h : Germ x) (e : y =ᶠ[arithmeticFilter] x) : Germ y := by
  obtain ⟨z,hz,f⟩ := h
  exact ⟨_,hz,e.trans f⟩

theorem Germ.correctable {z} (h : Germ z) (a : ℝ) (w : ℕ) (hw : 0 < w) :
    Correctable (fun d => a * (d : ℝ) ^ w * z d) := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨y,hy,t⟩ := Correctable.monomial_mul_span a w hw hx
  exact ⟨y,hy,t.congr' (by filter_upwards [e] with d hd; rw [hd])⟩

def R (P : SpecialGP) (d : ℕ) : ℝ := round (P.eval d)

theorem germ_of_small {x y : ℕ → ℝ} (hx : ∀ d, IsIntegralReal (x d)) (hy : Span y)
    (ht : Tendsto (fun d => x d + y d) arithmeticFilter (𝓝 0)) : Germ x := by
  refine ⟨_,hy.neg,?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp ht) 1 one_pos] with d hd
  rw [Real.dist_eq, sub_zero] at hd
  exact eq_neg_of_add_eq_zero_left (((hx d).add (hy.integral d)).eq_zero_of_abs_lt_one hd)

theorem germ_mul_step (P Q : SpecialGP)
    (h₁ : Correctable (fun d => P.eval d * R Q d))
    (h₂ : Correctable (fun d => Q.eval d * R P d))
    (h₃ : Correctable (fun d => P.eval d * Q.eval d)) :
    Germ (fun d => R P d * R Q d) := by
  obtain ⟨z,hz,ht⟩ := (h₁.add h₂).add h₃.neg
  apply germ_of_small (y := z) (fun d => (IsIntegralReal.intCast _).mul (IsIntegralReal.intCast _)) hz
  have h := ht.add ((special_residual P).mul (special_residual Q))
  rw [zero_mul,add_zero] at h
  apply h.congr
  intro d
  simp only [R]
  ring

def len : SpecialGP → ℕ
  | .atom _ _ _ => 1
  | .nest _ _ _ P => len P + 1

theorem rounded_product (P Q : SpecialGP) : Germ (fun d => R P d * R Q d) := by
  apply germ_mul_step
  · cases P with
    | atom a i hi => exact Correctable.monomial_mul_span a i hi (Span.rounded Q)
    | nest a i hi U =>
      simpa only [SpecialGP.eval,mul_assoc,R] using (rounded_product U Q).correctable a i hi
  · cases Q with
    | atom b j hj => exact Correctable.monomial_mul_span b j hj (Span.rounded P)
    | nest b j hj V =>
      simpa only [SpecialGP.eval,mul_assoc,R] using (rounded_product V P).correctable b j hj
  · cases P with
    | atom a i hi =>
      cases Q with
      | atom b j hj =>
        convert Correctable.monomial_mul_span (a*b) (i+j) (by omega) Span.one using 1
        funext d
        simp only [SpecialGP.eval,pow_add]
        ring
      | nest b j hj V =>
        convert Correctable.monomial_mul_span (a*b) (i+j) (by omega) (Span.rounded V) using 1
        funext d
        simp only [SpecialGP.eval,pow_add]
        ring
    | nest a i hi U =>
      cases Q with
      | atom b j hj =>
        convert Correctable.monomial_mul_span (a*b) (i+j) (by omega) (Span.rounded U) using 1
        funext d
        simp only [SpecialGP.eval,pow_add]
        ring
      | nest b j hj V =>
        convert (rounded_product U V).correctable (a*b) (i+j) (by omega) using 1
        funext d
        simp only [SpecialGP.eval,pow_add,R]
        ring
termination_by len P + len Q
decreasing_by all_goals simp only [len]; all_goals omega

theorem Span.mul_rounded {z} (hz : Span z) (P : SpecialGP) :
    Germ (fun d => z d * R P d) := by
  induction hz with
  | zero => simpa only [zero_mul] using Span.zero.germ
  | one => simpa only [one_mul,R] using (Span.rounded P).germ
  | rounded Q => exact rounded_product Q P
  | add _ _ ih ik => simpa only [add_mul] using ih.add ik
  | neg _ ih => simpa only [neg_mul] using ih.neg

theorem Span.mul {x y} (hx : Span x) (hy : Span y) : Germ (fun d => x d * y d) := by
  induction hy with
  | zero => simpa only [mul_zero] using Span.zero.germ
  | one => simpa only [mul_one] using hx.germ
  | rounded Q => exact hx.mul_rounded Q
  | add _ _ ih ik => simpa only [mul_add] using ih.add ik
  | neg _ ih => simpa only [mul_neg] using ih.neg

theorem Germ.mul {x y} (hx : Germ x) (hy : Germ y) : Germ (fun d => x d * y d) := by
  obtain ⟨a,ha,e⟩ := hx
  obtain ⟨b,hb,f⟩ := hy
  exact (ha.mul hb).congr (e.mul f)

theorem Germ.polynomial {z} (h : Germ z) (p : Polynomial ℝ) (hp : p.eval 0 = 0) :
    Correctable (fun d => p.eval (d : ℝ) * z d) := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨y,hy,t⟩ := Correctable.polynomial_mul_span p hp hx
  exact ⟨y,hy,t.congr' (by filter_upwards [e] with d hd; rw [hd])⟩

end NilBohr.Arithmetic
