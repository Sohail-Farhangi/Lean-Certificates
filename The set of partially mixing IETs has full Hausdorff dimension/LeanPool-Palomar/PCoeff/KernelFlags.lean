module

public import PCoeff.Undo

/-! # A labelled loop acts pointwise trivially on the peripheral space -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


theorem ker_walk (h : Walk p l q) (hp : p.Valid) (hy : height q y = 0) :
    height p (product ℝ l *ᵥ y) = 0 := by
  have he := height_walk h hp y
  rw [hy] at he
  have hg := congrArg (fun w ↦ w ᵥ* (product ℝ l)⁻¹) he
  rw [zero_vecMul,vecMul_vecMul,mul_nonsing_inv _ (by rw [h.det_product]; exact isUnit_one),
    vecMul_one] at hg
  exact hg.symm

theorem ker_flag (h : Walk p l q) (hp : p.Valid) (hy : height q y = 0) (i : Fin k) :
    up p (product ℝ l *ᵥ y) i = up q y i ∧ dn p (product ℝ l *ᵥ y) i = dn q y i := by
  induction h with
  | nil => simp [product]
  | @cons p r q e l he ht ih =>
    have hr := he.valid hp
    have hb : height p ((e.matrix ℝ * product ℝ l) *ᵥ y) = 0 := ker_walk (Walk.cons he ht) hp hy
    obtain ⟨h₁,h₂⟩ := flag_step (signed he hp (product ℝ l *ᵥ y)) i
    simp [hb] at h₁ h₂
    change up p ((e.matrix ℝ * product ℝ l) *ᵥ y) i = _ ∧
      dn p ((e.matrix ℝ * product ℝ l) *ᵥ y) i = _
    rw [← h₁,← h₂]
    exact ih hr hy

end Suspend

end PMix.Fixed
