module

public import PCoeff.AbsoluteWide

/-! # Two alternating forms for the two directions of product control -/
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

open PMix.Fixed.Order PMix.Fixed.Return PMix.Marker
variable {a b : Fin k} {L R : List (Fin k)} {A J : List (Arrow (Fin k))} (C : Cut p A J)


theorem transpose_admissible {δ : ℝ} (ha : ∀ i : Gaps p A J, Admissible δ (B.mat i)ᵀ)
    (w : List (Gaps p A J)) : Admissible δ (multiply B.mat w)ᵀ := by
  induction w with
  | nil => simpa [multiply] using Admissible.one B.dim δ
  | cons i w ih =>
    change Admissible δ (B.mat i * multiply B.mat w)ᵀ
    rw [Matrix.transpose_mul]
    exact ih.mul (ha _)

include C in
theorem pair_control {δ ε : ℝ} [NeZero B.dim] (hp : p.Valid)
    (hd : δ * B.dim ≤ 1) (he : ε * B.dim ≤ 1)
    (ha : ∀ i : Gaps p A J, Admissible δ (B.mat i))
    (hr : ∀ i : Gaps p A J, Admissible ε (B.mat i)ᵀ)
    (w : List (Gaps p A J)) :
    Controlled B.dual δ (multiply B.mat w) ∧
      Controlled B.symp ε (multiply B.mat w)ᵀ := by
  have hw := expand_walk C.left C.right w
  constructor
  · apply (Admissible.words ha w).controlled _ hd
    rw [B.reduced C hp]
    exact B.dual_preserved hp hw
  apply (B.transpose_admissible hr w).controlled _ he
  rw [B.reduced C hp,Preserves,transpose_transpose]
  exact B.symp_down hp (walk_form hp hw)

end Frame

end Absolute

end PMix.Fixed
