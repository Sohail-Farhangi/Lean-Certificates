module

public import Sharp.Trig

/-! # Real, even, normalized positive factors -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate
variable {I : Type} [Fintype I]

def unitFreq (k : ℤ) : ℝ := if k = 0 then 1 else 0

@[simp] theorem synth_unit (L : ℕ) (x : Torus) : synth L unitFreq x = 1 := by
  simp [synth,series,unitFreq,ite_mul]

theorem synth_add (L : ℕ) (a b : ℤ → ℝ) (x : Torus) :
    synth L (fun k => a k + b k) x = synth L a x + synth L b x := by
  simp only [synth,series,Complex.ofReal_add,add_mul,sum_add_distrib,Complex.add_re]

theorem synth_scale (L : ℕ) (r : ℝ) (a : ℤ → ℝ) (x : Torus) :
    synth L (fun k => r * a k) x = r * synth L a x := by
  simp [synth,series, mul_assoc,← mul_sum]

theorem synth_sum (L : ℕ) (a : I → ℤ → ℝ) (x : Torus) :
    synth L (fun k => ∑ i, a i k) x = ∑ i, synth L (a i) x := by
  simp only [synth, series, Complex.ofReal_sum,sum_mul,Complex.re_sum]
  rw [sum_comm]

structure Factor (L : ℕ) (a : ℤ → ℝ) : Prop where
  even : ∀ k, a (-k) = a k
  init : a 0 = 1
  pos : ∀ x, 0 < synth L a x

def adjust (r : ℝ) (a : ℤ → ℝ) (k : ℤ) := (1-r)*unitFreq k + r*a k

theorem Factor.adjusted {L : ℕ} {a : ℤ → ℝ} (h : Factor L a)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : Factor L (adjust r a) := by
  constructor
  · intro k; simp [adjust,unitFreq,h.even]
  · simp [adjust,h.init,unitFreq]
  · intro x
    unfold adjust
    rw [synth_add, synth_scale, synth_scale,synth_unit]
    rcases hr.eq_or_lt with h0|h0
    · simp [← h0]
    exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos h0 (h.pos x))

theorem flat_choice (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, (Q:ℝ)^2/(2*m+1) < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((Q:ℝ)^2/ε)
  rw [div_lt_iff₀ hε] at hm
  exact ⟨m,(div_lt_iff₀ (by positivity)).mpr (by nlinarith [(Nat.cast_nonneg (α := ℝ) m)])⟩


/-- Finite Fourier synthesis. The product of two Dirichlet kernels has a flat band;
the small negative part fits inside the spare constant coefficient. -/
theorem build_factor (Q : ℕ) (D : Set ℕ)
    (hD : ∀ r ∈ D, 0 < r ∧ r ≤ Q)
    (t : I → Torus) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {a d : ℝ} (ha : 0 < a) (hW : (1+a)*(∑ i, w i) < d)
    (hc : ∀ r ∈ D, (∑ i, w i * (charT r (t i)).re) = (∑ i, w i) - d) :
    ∃ L ≥ Q, ∃ b : ℤ → ℝ, Factor L b ∧ ∀ r ∈ D, b r = -a := by
  let W := ∑ i, w i
  have hw' : 0 ≤ W := sum_nonneg fun i _ => hw i
  change (1+a)*W < d at hW
  have hd : 0 < d-W := by nlinarith
  let c := a/(d-W)
  have hcp := div_pos ha hd
  have hε : 0 < 1-c*W := by
    unfold c
    field_simp
    linarith
  obtain ⟨m,hm⟩ := flat_choice Q hε
  let g := fun i (k : ℤ) => w i * (flat m Q k * (charT k (t i)).re)
  let b := fun k => (1-c*W)*unitFreq k + c*(∑ i, g i k)
  refine ⟨2*m+Q,by omega,b,⟨?_,?_,?_⟩,?_⟩
  · intro k
    simp only [b,unitFreq,g,neg_eq_zero,flat_even,charT_neg,Complex.conj_re]
  · have h0 : flat m Q 0 = 1 := flat_one _ _ _ (by simp)
    simp [b,unitFreq,g,h0,W]
  · intro x
    unfold b
    rw [synth_add,synth_scale,synth_scale,synth_unit,synth_sum _ g]
    have h (i : I) : w i * (-(1-c*W)) ≤ synth (2*m+Q) (g i) x := by
      unfold g
      rw [synth_scale, synth_translate]
      refine mul_le_mul_of_nonneg_left ?_ (hw i)
      linarith [flat_lower m Q (x+t i), flat_lower m Q (x + -t i)]
    have he := sum_le_sum (s := univ) fun i _ => h i
    rw [← sum_mul] at he
    have hl := mul_le_mul_of_nonneg_left he hcp.le
    change c * (W * -(1-c*W)) ≤ _ at hl
    nlinarith only [hl,sq_pos_of_pos hε]
  · intro r hr
    obtain ⟨hr₀,hrQ⟩ := hD r hr
    have h0 : (r:ℤ) ≠ 0 := by omega
    have he : flat m Q r = 1 := flat_one _ _ _ (by simpa using hrQ)
    simp only [b,unitFreq,g,ite_eq_right h0,mul_zero,zero_add,he,one_mul,hc r hr]
    change a/(d-W)*(W-d) = -a
    field_simp
    ring

end Sharp
