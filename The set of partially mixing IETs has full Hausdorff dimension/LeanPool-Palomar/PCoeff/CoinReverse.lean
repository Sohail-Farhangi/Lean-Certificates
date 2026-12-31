module

public import PCoeff.CoinRatio

/-! # A uniform direction floor for transpose products -/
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


include C in
theorem reverse_adm (hp : p.Valid) (hl : B.Lit J) (hk : 4 ≤ B.dim) :
    ∃ ε : ℝ, 0 < ε ∧ ε * B.dim ≤ 1 ∧ ∀ i : Gaps p A J,
      Admissible ε (B.mat i)ᵀ := by
  obtain ⟨c,hc,hg,hr⟩ := B.reverse_ratio C hl hk
  have hd : 0 < (B.dim:ℝ) := by exact_mod_cast (show 0 < B.dim by omega)
  have he := div_mul_cancel₀ c hd.ne'
  have : NeZero B.dim := ⟨by omega⟩
  refine ⟨c/B.dim,div_pos hc hd,he.trans_le hg,fun i ↦ ?_⟩
  apply Admissible.of_ratio (fun x y ↦ (B.mat_pos C hl i y x).le)
  · intro x
    exact (B.mat_ge C hp hl i 0 x).trans
      (single_le_sum (f:=(B.mat i)ᵀ.row x)
        (fun r _ ↦ (B.mat_pos C hl i r x).le) (mem_univ 0))
  · change IsUnit (B.mat i)ᵀ
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,← Matrix.isUnit_iff_isUnit_det]
    exact B.mat_unit C hp i
  rw [he]
  exact hr i

end Frame

end Absolute

end PMix.Fixed
