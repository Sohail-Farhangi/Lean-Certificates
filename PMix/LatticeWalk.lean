module

public import PMix.GridRows
public import PMix.Gain
public import PMix.Chunk

/-! # Each Rauzy step preserves the integral lattice in both directions -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {M : Square k}

theorem LatticeAction.one (k : ℕ) : LatticeAction (1 : Square k) :=
  fun x ↦ by rw [vecMul_one]

theorem LatticeAction.words (ha : ∀ i, LatticeAction (A i)) (w : List ι) :
    LatticeAction (multiply A w) := by
  induction w with
  | nil => exact LatticeAction.one k
  | cons i w ih => exact (ha i).mul ih

theorem undo_vec (x : Row k) (hm : IsUnit M) : (x ᵥ* M) ᵥ* M⁻¹ = x := by
  rw [vecMul_vecMul,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hm),vecMul_one]

theorem redo_vec (x : Row k) (hm : IsUnit M) : (x ᵥ* M⁻¹) ᵥ* M = x := by
  rw [vecMul_vecMul,Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hm),vecMul_one]

theorem LatticeAction.inverse (h : LatticeAction M) (hm : IsUnit M) : LatticeAction M⁻¹ := by
  intro x
  rw [← h (x ᵥ* M⁻¹),redo_vec _ hm]

end PMix.Window

namespace PMix.Rauzy
open PMix.Window

variable {k : ℕ} {e : Arrow (Fin k)} {p q : Rows (Fin k)} {l : List (Arrow (Fin k))}

theorem Step.lattice (h : Step p e q) : LatticeAction (e.matrix ℝ) := by
  intro x
  rw [gain_matrix]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun i ↦ a i - if i = e.loser then a e.winner else 0,?_⟩
    funext i
    have hv := congrFun ha i
    have hw := congrFun ha e.winner
    simp only [gain_other _ _ h.1,integerRow] at hw
    simp only [gain,integerRow] at hv
    simp only [integerRow,Int.cast_sub,apply_ite (Int.cast : ℤ → ℝ),Int.cast_zero,← hw,← hv,
      add_sub_cancel_right]
  · rintro ⟨a,rfl⟩
    exact ⟨fun i ↦ a i + if i = e.loser then a e.winner else 0,by
      ext i; simp [gain,integerRow]⟩

theorem Walk.lattice (h : Walk p l q) : LatticeAction (product ℝ l) := by
  induction h with
  | nil => exact LatticeAction.one k
  | cons he _ ih => exact he.lattice.mul ih

end PMix.Rauzy
