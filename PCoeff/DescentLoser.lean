module

public import PCoeff.DescentBack
public import PCoeff.DescentSign

/-! # A narrow winner cannot take a macroscopic loser -/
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

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

variable {D E : ℕ → ℝ} {W Z : ℕ → Fin k → ℝ}


theorem Approach.loser (h : Approach S q z D E W Z)
    (hb : ∀ᶠ n in atTop, Before p q e (W n) (Z n) (D n) (E n))
    (hw : z e.winner ≠ 0) (hm : e.winner ∈ S) : e.loser ∈ S := by
  by_contra hl
  obtain ⟨c,hc,hg⟩ := h.big _ hl
  let δ := min c (1/2)
  have hd : 0 < δ := lt_min hc (by norm_num)
  have ht : Tendsto (fun n ↦ |Z n e.winner|) atTop (𝓝 |z e.winner|) :=
    ((continuous_apply e.winner).continuousAt.tendsto.comp h.lim).abs
  have ha := half_pos (abs_pos.mpr hw)
  obtain ⟨n,hp,he,hs,hj,hu,hn⟩ :=
    (h.pos.and (hb.and (hg.and ((h.tight _ hm (1/2) (by norm_num)).and
      ((h.small (|z e.winner|/2 * δ) (mul_pos ha hd)).and
        (ht.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hw))))))))).exists
  change |z e.winner|/2 < |Z n e.winner| at hn
  have hmin : δ * D n ≤ min (W n e.loser) (D n - W n e.winner) := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans hs
    exact (mul_le_mul_of_nonneg_right (min_le_right c (1/2:ℝ)) hp.le).trans (by linarith)
  apply (he.2.2 (by linarith)).not_gt
  rw [mul_assoc] at hu
  exact hu.trans_lt ((mul_lt_mul_of_pos_right hn (mul_pos hd hp)).trans_le
    (mul_le_mul_of_nonneg_left hmin (abs_nonneg _)))

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
