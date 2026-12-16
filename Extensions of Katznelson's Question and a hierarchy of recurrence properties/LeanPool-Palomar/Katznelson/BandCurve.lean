module
public import Katznelson.ThinSlices

/-! A local spectrum has at most one large nonidentity value. Crucially, every earlier band is small. This stronger condition is preserved under arbitrary finite products, including the empty product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {B : ℕ} {β : ℝ}

def Rough (β : ℝ) (z : ℂ) := z ≠ 1 ∧ β < ‖z‖

structure Curve (β : ℝ) (f : Fin B → ℂ) : Prop where
  bounded : ∀ b, ‖f b‖ ≤ 1
  early : ∀ i j, i < j → Rough β (f j) → ‖f i‖ ≤ β

theorem in_product {I : Type} [Fintype I] (f : I → ℂ) (h : ∀ i, ‖f i‖ ≤ 1) (i : I) :
    ‖∏ t, f t‖ ≤ ‖f i‖ := by
  classical
  rw [norm_prod,← prod_erase_mul _ _ (mem_univ i)]
  exact mul_le_of_le_one_left (norm_nonneg _) (prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun j _ => h j))

theorem product {I : Type} [Fintype I] {f : I → Fin B → ℂ}
    (h : ∀ i, Curve β (f i)) : Curve β (fun b => ∏ i, f i b) := by
  constructor
  · intro b
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => (h i).bounded b)
  intro b c hbc hbad
  have ex : ∃ i, f i c ≠ 1 := by
    by_contra! he
    exact hbad.1 (prod_eq_one fun i _ => he i)
  obtain ⟨i,hi⟩ := ex
  have hu (a) := in_product (fun j => f j a) (fun j => (h j).bounded a) i
  exact (hu b).trans ((h i).early b c hbc ⟨hi,hbad.2.trans_le (hu c)⟩)

theorem unique_rough {f : Fin B → ℂ} (h : Curve β f) {i j : Fin B}
    (hi : Rough β (f i)) (hj : Rough β (f j)) : i = j := by
  rcases lt_trichotomy i j with h'|h'|h'
  · exact False.elim (hi.2.not_ge (h.early i j h' hj))
  · exact h'
  exact False.elim (hj.2.not_ge (h.early j i h' hi))

end Katznelson.Channels
end
