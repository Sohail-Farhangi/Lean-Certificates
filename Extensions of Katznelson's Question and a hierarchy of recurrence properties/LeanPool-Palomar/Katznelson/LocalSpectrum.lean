module
public import Katznelson.LocalLemma

/-! Appendix C, product conclusion: choose the band once and use independent local sample indices. Both constants are independent of the number of factors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {G U : I → Type}
   [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, Fintype (U i)] {B : ℕ}

theorem product_result [∀ i, Nonempty (U i)] {s : ∀ i, Fin B → U i → G i} {β : I → ℝ} {b : ℝ}
    (h : ∀ i, Fair (s i) (β i)) (hb : ∀ i, β i ≤ b) (hp : 0 ≤ b) (hn : 0 < B) :
    (∀ f : (∀ i, G i) → ℂ, f ≠ 0 → ∀ a : ℂ, (∀ x,
      mean (fun j => f (x + mixed (simultaneous s) j)) = a * f x) →
      ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ‖a-r‖ ≤ 1/(B:ℝ)+b) ∧
    (∀ A : Finset (∀ i, G i), (∀ x ∈ A, ∀ y ∈ A, ¬edges (mixed (simultaneous s)) x y) →
      (A.card:ℝ) ≤ Fintype.card (∀ i, G i) * ((1/(B:ℝ)+b)/(1+(1/(B:ℝ)+b)))) :=
  ⟨fun _ hf _ => every_eigenvalue (common h hb) hn hp hf,
   fun _ => mask_ratio (common h hb) hn hp⟩

end Katznelson.Channels
end
