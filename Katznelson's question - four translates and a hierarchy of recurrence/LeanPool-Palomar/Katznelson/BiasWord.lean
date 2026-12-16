module
public import Katznelson.BandSteps

/-! Even moments by character orthogonality on finite sample spaces. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

abbrev Slots (k : ℕ) := Bool × Fin k
variable {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G] {k : ℕ}

def way (b : Bool) (x : G) := if b then x else -x

def word (ψ : Dual G) (u : Slots k → I) (z : I → G) :=
  ∏ j, ψ (way j.1 (z (u j)))

theorem word_sum (ψ : Dual G) (z : I → G) (k : ℕ) :
    ∑ u : Slots k → I, word ψ u z = ((‖∑ i, ψ (z i)‖^2:ℝ):ℂ)^k := by
  have hg (i : I) : ψ (-z i) = conj (ψ (z i)) :=
    (ψ.map_neg_eq_inv _).trans (ψ.inv_apply_eq_conj _)
  unfold word
  rw [← Fintype.prod_sum (fun j : Slots k => fun i : I => ψ (way j.1 (z i))),
    Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [way,↓reduceIte,Bool.false_eq_true,hg,← map_sum,prod_const,card_univ,
    Fintype.card_fin,← mul_pow,Complex.sq_norm,Complex.mul_conj]

omit [Fintype I] in
theorem word_unit (ψ : Dual G) (u : Slots k → I) (z : I → G) :
    ‖word ψ u z‖ = 1 := by simp [word,norm_prod,AddChar.norm_apply]

omit [Fintype G] in
theorem way_add (b : Bool) (x y : G) : way b (x+y) = way b x + way b y := by
  cases b <;> simp [way,neg_add_rev,add_comm]

omit [Fintype G] [Fintype I] in
theorem word_add (ψ : Dual G) (u : Slots k → I) (z v : I → G) :
    word ψ u (z+v) = word ψ u z * word ψ u v := by
  simp only [word,Pi.add_apply,way_add,AddChar.map_add_eq_mul,prod_mul_distrib]

end Katznelson.Channels
end
