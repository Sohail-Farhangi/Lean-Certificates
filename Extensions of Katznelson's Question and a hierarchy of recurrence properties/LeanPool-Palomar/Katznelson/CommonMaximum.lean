module
public import Katznelson.LocalSpectrum

/-! The maximum over a nonempty collection of ranks; no extra coordinate and no dependence on its cardinality. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {G U : I → Type}
   [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, Fintype (U i)] {B : ℕ}

theorem common_max [Nonempty I] [∀ i, Nonempty (U i)]
    {s : ∀ i, Fin B → U i → G i} {β : I → ℝ}
    (h : ∀ i, Fair (s i) (β i)) (hp : ∀ i, 0 < β i) (hn : 0 < B) :
    let b := univ.sup' univ_nonempty β
    (∀ f : (∀ i, G i) → ℂ, f ≠ 0 → ∀ a : ℂ, (∀ x,
      mean (fun j => f (x + mixed (simultaneous s) j)) = a * f x) →
      ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ‖a-r‖ ≤ 1/(B:ℝ)+b) ∧
    (∀ A : Finset (∀ i, G i), (∀ x ∈ A, ∀ y ∈ A, ¬edges (mixed (simultaneous s)) x y) →
      (A.card:ℝ) ≤ Fintype.card (∀ i, G i) * ((1/(B:ℝ)+b)/(1+(1/(B:ℝ)+b)))) := by
  let b := univ.sup' univ_nonempty β
  have hb : ∀ i, β i ≤ b := fun i => le_sup' β (mem_univ i)
  obtain ⟨i⟩ := ‹Nonempty I›
  exact product_result h hb ((hp i).le.trans (hb i)) hn

end Katznelson.Channels
end
