module

public import PMix.Blade
public import Mathlib.Data.Int.Interval

/-! # The integer lattice in the row norm -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {x y : Row k} {M N : Square k}

def integerRow (a : Fin k → ℤ) : Row k := fun i ↦ a i

def Grid (x : Row k) := ∃ a : Fin k → ℤ, x = integerRow a

theorem grid_zero (k : ℕ) : Grid (0 : Row k) := ⟨0,by ext; simp [integerRow]⟩

theorem Grid.sub (hx : Grid x) (hy : Grid y) : Grid (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by ext; simp [integerRow]⟩

theorem Grid.lower (hx : Grid x) (hn : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! he
    exact hn (by ext; simp [integerRow,he])
  refine le_trans ?_ (abs_entry (integerRow a) i)
  have h : (1:ℤ) ≤ |a i| := abs_pos.mpr hi
  unfold integerRow
  exact_mod_cast h

theorem Grid.sep (hx : Grid x) (hy : Grid y) (hne : x ≠ y) :
    1 ≤ ‖x-y‖ := (hx.sub hy).lower (sub_ne_zero.mpr hne)

theorem Grid.cross_lower (hx : Grid x) (hy : Grid y) (hn : cross x y ≠ 0) :
    1 ≤ ‖cross x y‖ := by
  obtain ⟨i,hi⟩ : ∃ i, cross x y i ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  have h : Grid (cross x y i) := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨fun j ↦ a i * b j - a j * b i,by ext; simp [cross,integerRow]⟩
  exact (h.lower hi).trans (norm_le_pi_norm _ i)

def LatticeAction (M : Square k) : Prop := ∀ x, Grid (x ᵥ* M) ↔ Grid x

theorem LatticeAction.mul (hm : LatticeAction M) (hn : LatticeAction N) :
    LatticeAction (M*N) := by
  intro x
  rw [← vecMul_vecMul,hn _,hm _]

end PMix.Window
