module
public import Katznelson.CircleAligned

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

theorem prod_mono {I : Type} {f g : I → ℝ} {s : Finset I}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [prod_insert hb,prod_insert hb]
    rw [forall_mem_insert] at hf h
    exact mul_le_mul h.1 (ih hf.2 h.2) (prod_nonneg hf.2) (hf.1.trans h.1)

variable {n p : ℕ}

abbrev Corner (n p : ℕ) := Fin n → ZMod p

def factor (i : Fin n) (x : Fin n → ℝ) (j : Fin n) (a : ZMod p) :=
  if j ≤ i then hat p (x j) a else if a = 0 then (1:ℝ) else 0

/-- The unused coordinates are fixed at zero; this is exactly the
multilinear interpolation of a table with i+1 arguments. -/
def weight (i : Fin n) (x : Fin n → ℝ) (a : Corner n p) :=
  ∏ j, factor i x j (a j)

theorem factor_pos (i : Fin n) (x : Fin n → ℝ) (j : Fin n) (a : ZMod p) :
    0 ≤ factor i x j a := by unfold factor; split_ifs <;> first | exact hat_pos _ _ | norm_num

theorem weight_pos (i : Fin n) (x : Fin n → ℝ) (a : Corner n p) : 0 ≤ weight i x a :=
  prod_nonneg (fun _ _ => factor_pos _ _ _ _)

theorem dominant (i : Fin n) (x : Fin n → ℝ) :
    ∃ a : Corner n p, 1 ≤ (2:ℝ)^n * weight i x a := by
  have hh (j) : ∃ a : ZMod p, 1/2 ≤ factor i x j a := by
    by_cases h : j ≤ i
    · simpa only [factor,ite_eq_left h] using (peak (p := p) (x j))
    exact ⟨0,by simp [factor,h]; norm_num⟩
  choose a ha using hh
  refine ⟨a,?_⟩
  have ht := prod_mono (s := univ) (f := fun _ : Fin n => (1:ℝ))
    (g := fun j => 2 * factor i x j (a j)) (fun _ _ => zero_le_one)
    (fun j _ => by linarith [ha j])
  simpa only [prod_const_one,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,weight]
    using ht

variable [NeZero p]

theorem mass (i : Fin n) (x : Fin n → ℝ) : ∑ a : Corner n p, weight i x a = 1 := by
  simp only [weight]
  rw [← Fintype.prod_sum (factor i x)]
  refine prod_eq_one fun j _ => ?_
  by_cases h : j ≤ i <;> simp [factor,h,hat_mass]

end Katznelson.FiniteRotation.Table
end
