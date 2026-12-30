module

public import Sharp.Cube
public import Sharp.Pair

/-! # Independent Boolean flips and reverse hypercontractivity -/

@[expose] public section

noncomputable section
open Finset Real

namespace Sharp

variable {n : ℕ}

def coin (ρ : ℝ) (i : Bit) := if i = 0 then (1+ρ)/2 else (1-ρ)/2
def noiseMass (ρ : ℝ) (z : Cube n) : ℝ := ∏ i, coin ρ (z i)
def noise (ρ : ℝ) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ z, noiseMass ρ z * f (x+z)
def pn (p : ℝ) (f : Cube n → ℝ) : ℝ := (avg (fun x => (f x)^p)) ^ p⁻¹
def sectionAt (f : Cube (n+1) → ℝ) (b : Bit) : Cube n → ℝ := fun x => f (cons b x)

theorem noise_cons (ρ : ℝ) (f : Cube (n+1) → ℝ) (i : Bit) (x : Cube n) :
    noise ρ f (cons i x) =
      (1+ρ)/2 * noise ρ (sectionAt f i) x +
      (1-ρ)/2 * noise ρ (sectionAt f (i+1)) x := by
  unfold noise
  rw [sum_cons, mul_sum, mul_sum]
  simp only [cons_add, add_zero, sectionAt, noiseMass, Fin.prod_univ_succ, cons_zero, cons_succ]
  simp [coin, mul_assoc]

theorem pn_cons {p : ℝ} (hp : 0 < p) (f : Cube (n+1) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    pn p f = twoNorm p (pn p (sectionAt f 0)) (pn p (sectionAt f 1)) := by
  have h (b : Bit) : 0 ≤ avg (fun x => (sectionAt f b x)^p) :=
    div_nonneg (sum_nonneg fun _ _ => rpow_nonneg (hf _) _) (by positivity)
  unfold pn twoNorm
  rw [rpow_inv_rpow (h 0) hp.ne', rpow_inv_rpow (h 1) hp.ne', avg_cons]
  rfl

theorem noise_pair (ρ : ℝ) (f g : Cube (n+1) → ℝ) :
    dot f (noise ρ g) =
      let a := (1+ρ)/2
      let b := (1-ρ)/2
      let c := fun i j => dot (sectionAt f i) (noise ρ (sectionAt g j))
      (a*c 0 0 + b*c 0 1 + (a*c 1 1 + b*c 1 0))/2 := by
  unfold dot
  rw [avg_cons]
  simp only [noise_cons, sectionAt, zero_add, bit_double, avg, mul_add, sum_add_distrib]
  simp only [mul_left_comm (f (_ : Cube (n+1))), ← mul_sum]
  ring


/-- Appendix A: the two-function form, for both signs of the correlation. -/
theorem reverse_hypercontractivity {ρ : ℝ} (hr : |ρ| < 1)
    (f g : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    pn (1-|ρ|) f * pn (1-|ρ|) g ≤ dot f (noise ρ g) := by
  have hp := sub_pos.mpr hr
  induction n with
  | zero =>
    have h (f : Cube 0 → ℝ) (hf : ∀ x, 0 ≤ f x) :
        pn (1-|ρ|) f = f 0 := by
      unfold pn
      rw [avg_zero_dim, ← rpow_mul (hf _), mul_inv_cancel₀ hp.ne', rpow_one]
    rw [h f hf, h g hg, dot, avg_zero_dim, noise, Fintype.sum_unique]
    simp [noiseMass]
  | succ n ih =>
    let p := 1-|ρ|
    have pos (f : Cube (n+1) → ℝ) (h : ∀ x, 0 ≤ f x) (i : Bit) :
        0 ≤ pn p (sectionAt f i) :=
      rpow_nonneg (div_nonneg (sum_nonneg fun _ _ => rpow_nonneg (h _) _) (by positivity)) _
    have h (i j : Bit) := ih (sectionAt f i) (sectionAt g j)
      (fun _ => hf _) (fun _ => hg _)
    rw [pn_cons hp f hf, pn_cons hp g hg, noise_pair]
    refine (two_point hr (pos f hf 0) (pos f hf 1) (pos g hg 0) (pos g hg 1)).trans ?_
    have ha : 0 ≤ (1+ρ)/2 := by linarith [(abs_lt.mp hr).1]
    have hb : 0 ≤ (1-ρ)/2 := by linarith [(abs_lt.mp hr).2]
    dsimp only [p]
    linarith only [mul_le_mul_of_nonneg_left (h 0 0) ha, mul_le_mul_of_nonneg_left (h 1 1) ha,
      mul_le_mul_of_nonneg_left (h 0 1) hb, mul_le_mul_of_nonneg_left (h 1 0) hb]

end Sharp
