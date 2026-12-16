module
public import Glasner.Stages

/-! Uniform lower and upper bounds, by induction with a telescoping error budget.
The estimates apply at every point of every sphere. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation

namespace Ladder
variable (C : Ladder)

theorem long : Monotone (fun k => (C.A k).L) := by
  apply monotone_nat_of_le_succ
  intro k
  change (C.A k).L ≤ (C.A (k+1)).L
  rw [C.step]
  exact (C.E k).extend

theorem one (k : ℕ) : |((1:ℤ):ℝ)| ≤ (C.A k).L := by
  simpa using (show (1:ℝ) ≤ (C.A k).L by exact_mod_cast (C.A k).pos)

theorem apart (n : ℕ) (z : Spin) : sep/2 + C.r n ≤
    dist ((C.A n).F (twist (C.A n).m 1 * z)) ((C.A n).F z) := by
  induction n generalizing z with
  | zero =>
    rw [C.base,C.init,add_halves]
    change sep ≤ dist (twist 4 1 * z) z
    simpa [sep] using (spin_right (twist 4 1) 1 z).ge
  | succ n ih =>
    rw [C.step n,(C.E n).base z]
    have he := (C.E n).old 1 (C.one n) z
    have hi := ih ((C.E n).P z)
    have h := dist_triangle
      ((C.A n).F (twist (C.A n).m 1 * (C.E n).P z))
      ((C.E n).B.F (twist (C.E n).B.m 1 * z))
      ((C.A n).F ((C.E n).P z))
    rw [dist_comm] at he
    linarith

def delta (k n : ℕ) (t : ℤ) (z : Spin) : Prop :=
  dist ((C.A n).F (twist (C.A n).m t * z)) ((C.A n).F (twist (C.A n).m 1 * z))
    ≤ 2 * (C.r k - C.r n)

theorem held {k : ℕ} {t : ℤ} (ht : t ∈ (C.E k).S) {n : ℕ} (hn : k+1 ≤ n)
    (z : Spin) : C.delta k n t z := by
  induction n,hn using Nat.le_induction generalizing z with
  | base =>
    rw [delta,C.step]
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add ((C.E k).fresh t ht z) ((C.E k).old 1 (C.one k) z)).trans (by linarith))
  | succ n hn ih =>
    have hle : |(t:ℝ)| ≤ (C.A n).L := by
      apply le_trans _ (Nat.cast_le.mpr (C.long hn))
      change _ ≤ ((C.A (k+1)).L:ℝ)
      rw [C.step]
      exact (C.E k).bound t ht
    rw [delta,C.step]
    have hi := ih ((C.E n).P z)
    unfold delta at hi
    exact (dist_triangle4_right _ _ _ _).trans
      ((add_le_add (add_le_add ((C.E n).old t hle z) ((C.E n).old 1 (C.one n) z))
        hi).trans (by linarith))

end Ladder

end Katznelson.Glasner
end
