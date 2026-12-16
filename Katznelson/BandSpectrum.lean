module
public import Katznelson.BandJoin

/-! The precise spectral and density estimates of Appendix C, before adjoining the low complete-graph factor. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {X U : Type} [AddCommGroup X] [Fintype U] {B : ℕ} {β : ℝ}

def mixed (s : Fin B → U → X) (t : Fin B × U) := s t.1 t.2

theorem mixed_value {s : Fin B → U → X} (h : Fair s β) (hb : 0 < B) (hp : 0 ≤ β)
    (ψ : Dual X) : ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ‖eigen (mixed s) ψ - r‖ ≤ 1/(B:ℝ) + β := by
  unfold eigen
  rw [mean_prod]
  exact curve_close (h ψ) hb hp

theorem mixed_real {s : Fin B → U → X} (h : Fair s β) (hb : 0 < B) (hp : 0 ≤ β)
    (ψ : Dual X) : -(1/(B:ℝ) + β) ≤ (eigen (mixed s) ψ).re := by
  obtain ⟨r,hr,he⟩ := mixed_value h hb hp ψ
  have hh := le_trans (Complex.abs_re_le_norm _) he
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hh
  linarith [hr.1]

variable [Fintype X] [Nonempty U]

theorem mask_ratio {s : Fin B → U → X} (h : Fair s β) (hb : 0 < B) (hp : 0 ≤ β)
    {A : Finset X} (ha : ∀ x ∈ A, ∀ y ∈ A, ¬edges (mixed s) x y) :
    (A.card:ℝ) ≤ Fintype.card X * ((1/(B:ℝ)+β)/(1+(1/(B:ℝ)+β))) := by
  have : Nonempty (Fin B) := ⟨⟨0,hb⟩⟩
  exact ratio (by positivity) (mixed_real h hb hp) ha

end Katznelson.Channels
end
