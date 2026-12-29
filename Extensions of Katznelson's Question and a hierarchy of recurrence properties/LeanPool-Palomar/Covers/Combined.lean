module
public import Covers.Assembly
public import Covers.Counting

/-! Simultaneous cyclic output, error and rarity control. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches
open scoped Real ComplexConjugate

variable {ξ : ℝ}
variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U M : ℕ} {δ : ℝ}

namespace Wheel
variable (C : Wheel B w β M K U δ)

theorem trigger [Nonempty I] [DecidableEq I] (hB : ∀ i, 0 < B i)
    (h : (Fintype.card (Cell B):ℝ) < ξ*C.N) :
    Less ξ (fun v : C.X × C.MasksAt => C.bad v.1 v.2 = true) := by
  apply sections
  intro x A ha
  apply C.perHigh h x A
  intro y hy
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  let j : Fin (B i) := ⟨0,hB i⟩
  exact ⟨⟨i,j⟩,((light_iff _).mp (ha y hy) i j).trans (by norm_num)⟩

end Wheel

theorem chooseWheel [Nonempty I] [DecidableEq I]
    (B : I → ℕ) (w : ∀ i, Fin (B i) → ℕ) (β : I → ℝ) (K U : ℕ) {δ ξ : ℝ}
    (hb : ∀ i, 0 < B i) (hβ : ∀ i, 0 < β i)
    (hm : 2 ≤ M) (hK : 2 ≤ K) (hd : 0 < δ) (hx : 0 < ξ) :
    ∃ U' ≥ U, ∃ C : Wheel B w β M K U' δ, (∀ x, Less ξ (C.rare x)) ∧
      (∀ y, Less ξ (fun x => C.rare x y)) ∧
      Less ξ (fun v : C.X × C.MasksAt => C.bad v.1 v.2 = true) := by
  obtain ⟨A,hA⟩ := exists_nat_gt ((Fintype.card (Cell B):ℝ)/ξ)
  obtain ⟨C⟩ := assemble (w:=w) (U:=max U A) hm hK hb hβ hd
  have he : (Fintype.card (Cell B):ℝ) < ξ*C.N := by
    rw [mul_comm,← div_lt_iff₀ hx]
    exact hA.trans (by exact_mod_cast (le_max_right U A).trans_lt C.lower)
  exact ⟨_,le_max_left _ _,C,C.perHigh he,C.perMask he,C.trigger hb he⟩

variable (C : Wheel B w β M K U δ)

omit [Fintype I] in
theorem Wheel.high_cycle : IsAddCyclic C.X := (AddGroup.isAddCyclic_prod_iff.mp C.cycle).1

omit [Fintype I] in
theorem Wheel.mask_cycle : IsAddCyclic C.MasksAt :=
  (AddGroup.isAddCyclic_prod_iff.mp C.cycle).2.1

omit [Fintype I] in
theorem Wheel.relative : (Nat.card C.X).Coprime (Nat.card C.MasksAt) :=
  (AddGroup.isAddCyclic_prod_iff.mp C.cycle).2.2

end Katznelson.Gears
end
