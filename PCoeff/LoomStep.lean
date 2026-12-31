module

public import PCoeff.LoomFree

/-! # Score monotonicity for one Rauzy step on a solitary class -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}

variable {Y : Fin k → ℝ} {e : Arrow (Fin k)}

theorem score_step (he : Step p e r) (h : Walk r l q) (hp : p.Valid) (hf : Start p)
    (hs : WidthStep e x Y) (hw : Widths l Y X) (hj : q.jump X w = -d)
    (hd : 0 < d) (hl : 2*d < X w) (hz : e.matrix ℝ *ᵥ z ∈ cone p) :
    value p x (e.matrix ℝ *ᵥ z) (product ℝ (e::l) *ᵥ Pi.single w 1) (-d) ≤
      value r Y z (product ℝ l *ᵥ Pi.single w 1) (-d) := by
  have hh := reflect_share he hp hs (fun a ha hg ↦ reflected he h hp hf hs hw hj hd hl ha hg)
  apply sub_nonpos.mp
  rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec] at hh ⊢
  rw [single_change he hp hs _ _ _ hz]
  exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (sub_nonpos.mpr hh)

end Thread

end Hinge

end Prism
end PMix.Fixed
