module

public import PMix.Qualified
public import PMix.MarkedRatios

/-! # Applying the free-window estimate to actual selected return alphabets -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Window PMix.Tree Finset
open scoped Matrix
namespace PMix.Rauzy

variable {k : ℕ} {p q : Rows (Fin k)} {l : List (Arrow (Fin k))} {x : Row k}

theorem Walk.tall (h : Walk p l q) (hx : Tall x) : Tall (x ᵥ* product ℝ l) := by
  induction h generalizing x with
  | nil => simpa [product] using hx
  | @cons p q r e l he _ ih =>
    change Tall (x ᵥ* (e.matrix ℝ * product ℝ l))
    rw [← vecMul_vecMul,gain_matrix]
    exact ih (hx.after_gain _ _)

end PMix.Rauzy
namespace PMix.Reversal.Marking
open PMix.Rauzy

variable {n d : ℕ} (M : Marking n)

theorem lattice_matrix (i : M.Letter) : LatticeAction (M.matrix i) :=
  (segment_walk M.left M.right i.property.1).lattice

theorem grouped_positive (hd : 0 < d) (i : Chunk M.Letter d) (a b : Fin (n+1)) :
    1 ≤ M.grouped d i a b := by
  obtain ⟨w,hw⟩ := i
  change 1 ≤ multiply M.matrix w a b
  induction w using List.reverseRecOn with
  | nil => simp [← hw] at hd
  | append_singleton w i _ =>
    obtain ⟨_,_,_,ha⟩ := M.spread_exists
    have hu := Admissible.words ha w
    rw [multiply_append,Matrix.mul_apply]
    apply (hu.grows a).trans
    apply sum_le_sum
    intro j _
    apply le_mul_of_one_le_right (hu.nonneg a j)
    simpa only [multiply,List.map_singleton,List.prod_singleton] using M.entry_lower i j b

end PMix.Reversal.Marking
