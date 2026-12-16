module
public import Katznelson.SwitchCommon

/-! Appendix C. Use Kit.side, Kit.horizontal, Kit.high, Kit.high_rev, Kit.vertical and Kit.protected_step for the local estimates. Channels.common, every_eigenvalue and mask_ratio handle the product assertion. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

/-- The simultaneous local construction (Lemma C.1). All the angular, graph,
cyclic and spectral data belong to the same kit. The two strict bounds include
the union over every band. Only one channel index occurs in a phase input. -/
theorem simultaneous [Fintype I] [Nonempty I] [DecidableEq I]
    (B : I → ℕ) (w : ∀ i, Fin (B i) → ℕ) (β : I → ℝ) (K U : ℕ) {δ ξ : ℝ}
    (hb : ∀ i, 0 < B i) (hβ : ∀ i, 0 < β i)
    (hK : 2 ≤ K) (hd : 0 < δ) (hx : 0 < ξ) :
    ∃ U' ≥ U, ∃ C : Kit B w β K U' δ, (∀ x, Less ξ (C.rare x)) ∧
      (∀ y, Less ξ (fun x => C.rare x y)) ∧
      Less ξ (fun v : C.X × C.MasksAt => C.bad v.1 v.2 = true) := by
  obtain ⟨A,hA⟩ := exists_nat_gt ((Fintype.card (Cell B):ℝ)/ξ)
  obtain ⟨C⟩ := install (w:=w) (U:=max U A) hK hb hβ hd
  have he : (Fintype.card (Cell B):ℝ) < ξ*C.N := by
    rw [mul_comm,← div_lt_iff₀ hx]
    exact hA.trans (by exact_mod_cast (le_max_right U A).trans_lt C.lower)
  exact ⟨_,le_max_left _ _,C,C.perHigh he,C.perMask he,C.trigger hb he⟩

variable (C : Kit B w β K U δ)

theorem Kit.high_cycle : IsAddCyclic C.X := (AddGroup.isAddCyclic_prod_iff.mp C.cycle).1

theorem Kit.mask_cycle : IsAddCyclic C.MasksAt :=
  (AddGroup.isAddCyclic_prod_iff.mp C.cycle).2.1

theorem Kit.relative : (Nat.card C.X).Coprime (Nat.card C.MasksAt) :=
  (AddGroup.isAddCyclic_prod_iff.mp C.cycle).2.2

end Katznelson.Switches
end
