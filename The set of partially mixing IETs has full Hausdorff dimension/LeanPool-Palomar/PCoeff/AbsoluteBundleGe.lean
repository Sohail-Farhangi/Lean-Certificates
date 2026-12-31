module

public import PCoeff.AbsoluteWide

/-! # Positive integral entries in every nonempty bundle -/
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

namespace Frame
variable (B : Frame p)

open PMix.Wedge

open PMix.Fixed.Order
variable {a b : Fin k} {L R : List (Fin k)}

open PMix.Fixed.Return PMix.Marker
variable {A J : List (Arrow (Fin k))} (C : Cut p A J)

open PMix.Fixed.Radial.Plant
variable {ι : Type} {δ : ℝ} {d : ℕ}


include C

theorem mul_ge (hp : p.Valid) (hl : B.Lit J) (hk : 4 ≤ B.dim)
    (w : List (Gaps p A J)) (hw : 0 < w.length) (x y : Fin B.dim) :
    1 ≤ multiply B.mat w x y := by
  have : NeZero B.dim := ⟨by omega⟩
  induction w generalizing x with
  | nil => simp at hw
  | cons i w ih =>
    change 1 ≤ (B.mat i * multiply B.mat w) x y
    by_cases ht : 0 < w.length
    · rw [Matrix.mul_apply]
      have hz (a) := one_le_mul_of_one_le_of_one_le (B.mat_ge C hp hl i x a) (ih ht a)
      exact (hz 0).trans (single_le_sum (fun a _ ↦ zero_le_one.trans (hz a)) (Finset.mem_univ _))
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos ht),show
      multiply B.mat ([] : List (Gaps p A J)) = 1 from rfl,Matrix.mul_one]
    exact B.mat_ge C hp hl i x y

theorem bundle_ge (hp : p.Valid) (hl : B.Lit J) (hk : 4 ≤ B.dim)
    (f : ι → Bundle (Gaps p A J)) (i : ι) (x y : Fin B.dim) : 1 ≤ B.bundle f i x y := by
  rw [B.bundle_eq C hp]
  exact B.mul_ge C hp hl hk _ (by rw [List.length_ofFn]; exact (f i).pos) _ _

end Frame

end Absolute

end PMix.Fixed
