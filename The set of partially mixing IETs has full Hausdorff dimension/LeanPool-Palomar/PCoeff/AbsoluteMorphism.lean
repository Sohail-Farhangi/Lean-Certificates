module

public import PCoeff.AbsoluteProject
public import PCoeff.KernelFlags

/-! # The quotient representation of the endomorphisms preserving the radical -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}


variable {M N : Matrix (Fin k) (Fin k) ℝ}

def Descends (p : Rows (Fin k)) (M : Matrix (Fin k) (Fin k) ℝ) :=
  ∀ x, height p x = 0 → height p (M *ᵥ x) = 0

theorem Descends.mul (h : Descends p M) (g : Descends p N) : Descends p (M*N) := by
  intro x hx
  rw [← mulVec_mulVec]
  exact h _ (g _ hx)

theorem descends_walk (hp : p.Valid) (hl : Walk p l p) : Descends p (product ℝ l) :=
  fun _ h ↦ ker_walk hl hp h

namespace Frame
variable (B : Frame p)

theorem cut_zero : B.cut *ᵥ x = 0 ↔ height p x = 0 := by
  constructor
  · intro h
    have he := B.restore x
    rw [h,mulVec_zero] at he
    rw [← B.projects x,← he]
    exact map_zero (row p)
  intro h
  apply B.inc_inj
  change B.inc *ᵥ (B.cut *ᵥ x) = B.inc *ᵥ 0
  rw [B.restore,mulVec_zero]
  exact B.pure _ (B.within _) ((B.projects x).trans h)

def down (M : Matrix (Fin k) (Fin k) ℝ) := B.cut * M * B.inc

theorem intertwine (h : Descends p M) : B.down M * B.cut = B.cut * M := by
  apply cols_ext
  intro x
  rw [down,← mulVec_mulVec,← mulVec_mulVec,B.restore,← mulVec_mulVec,← mulVec_mulVec]
  apply sub_eq_zero.mp
  rw [← mulVec_sub,← mulVec_sub]
  exact B.cut_zero.mpr (h _ ((map_sub (row p) _ _).trans (sub_eq_zero.mpr (B.projects x))))

theorem down_mul (h : Descends p M) (N : Matrix (Fin k) (Fin k) ℝ) :
    B.down (M*N) = B.down M * B.down N := by
  change B.down (M*N) = B.down M * (B.cut * N * B.inc)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,B.intertwine h,Matrix.mul_assoc B.cut]
  rfl

theorem down_one : B.down 1 = 1 := by rw [down,Matrix.mul_one,B.cut_inc]

end Frame

end Absolute

end PMix.Fixed
