module
public import Revision.XIJoin

/-! The exponents over an identified coordinate add, with an extra factor for the order of vanishing. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [DecidableEq I] [Fintype I]
theorem puncture {A : Type} [CommMonoid A] (i : I) (F : I → A) :
    ∏ l, F l = F i * ∏ l : Rest i, F l.val := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  symm
  refine Finset.prod_bij (fun l _ => l.val) (fun l _ =>
    Finset.mem_erase.mpr ⟨l.property,Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  intro l hl
  exact ⟨⟨l,(Finset.mem_erase.mp hl).1⟩,Finset.mem_univ _,rfl⟩

theorem join_weight (w : I → ℕ) (b : Rest i) (k : ℕ) (f : R) :
    multiplier (joined w i b k) f =
      meetAt i b (multiplier w f) * atX b (Polynomial.derivative f)^k := by
  unfold multiplier
  rw [puncture i,map_mul,map_prod,map_pow,meet_atX,pinch_i]
  simp only [joined,map_pow,meet_atX,pinch_val,pow_add,Finset.prod_mul_distrib]
  have he (l : Rest i) :
      atX l (Polynomial.derivative f) ^ (if l = b then w i + k else 0) =
        if l = b then atX l (Polynomial.derivative f) ^ (w i + k) else 1 := by
    split <;> simp
  simp only [he,Finset.prod_ite_eq',Finset.mem_univ,↓reduceIte,pow_add]
  ring


end Katznelson.Substitutions
end
