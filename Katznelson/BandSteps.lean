module
public import Katznelson.BandDiagram

/-! Local graph input. The random part at each band ranges over a subgroup containing every later prescribed phase displacement. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {G U : Type} [AddCommGroup G] [Fintype G] [Fintype U] [Nonempty U]
  {V : Type} [AddCommGroup V] {β : ℝ}

def Bias (z : U → V) (β : ℝ) := ∀ ψ : Dual V, ψ ≠ 0 → ‖eigen z ψ‖ ≤ β

def translate (c : G) (w : V →+ G) (z : U → V) := fun j => c + w (z j)

omit [Fintype G] [Nonempty U] in
theorem phase_sum (ψ : Dual G) (c : G) (w : V →+ G) (z : U → V) :
    eigen (translate c w z) ψ = ψ c * eigen z (ψ.compAddMonoidHom w) := by
  simp only [eigen,mean,translate,AddChar.map_add_eq_mul,← mul_sum,← mul_div_assoc]
  rfl

theorem visible {c : G} {w : V →+ G} {z : U → V} (h : Bias z β)
    (ψ : Dual G) (he : β < ‖eigen (translate c w z) ψ‖) :
    eigen (translate c w z) ψ = ψ c ∧ ∀ v, ψ (w v) = 1 := by
  rw [phase_sum,norm_mul,ψ.norm_apply,one_mul] at he
  have h0 : ψ.compAddMonoidHom w = 0 := Classical.byContradiction
    (fun hh => he.not_ge (h _ hh))
  rw [phase_sum,h0,eigen_zero,mul_one]
  exact ⟨rfl,fun v => DFunLike.congr_fun h0 v⟩

theorem translated_fair {B : ℕ} {H : Fin B → Type} [∀ i, AddCommGroup (H i)]
    (c : Fin B → G) (w : ∀ i, H i →+ G) (z : ∀ i, U → H i)
    (hit : ∀ i j, i < j → ∃ v, w i v = c j) (bias : ∀ i, Bias (z i) β) :
    Fair (fun b => translate (c b) (w b) (z b)) β := by
  intro ψ
  refine ⟨fun i => eigen_norm _ _,fun i j hij hj => ?_⟩
  by_contra! hi
  obtain ⟨v,hv⟩ := hit i j hij
  apply hj.1
  exact (visible (c:=c j) (w:=w j) (bias j) ψ hj.2).1.trans
    (by rw [← hv]; exact (visible (c:=c i) (w:=w i) (bias i) ψ hi).2 v)

end Katznelson.Channels
end
