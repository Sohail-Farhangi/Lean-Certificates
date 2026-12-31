module

public import PCoeff.RainAdvance
public import PCoeff.EdgeInset

/-! # Conservation of the interior length of each rank interval -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Rain
variable {F G : Set ℝ}


theorem balance (hp : p.Valid) (hx : ∀ i, 0 < x i) (hn : 0 < n) (hd : 0 ≤ d)
    (f : Fin k → ℝ) (t : ℝ) (i : Fin k) :
    share (tile p x f n d t) (inset p.top x i d) =
    share (tile p x f n d (t+p.jump f i)) (inset p.bottom x i d) := by
  have he : tile p x f n d t ∩ inset p.top x i d =
      (fun a ↦ a + p.jump x i) ⁻¹'
        (tile p x f n d (t+p.jump f i) ∩ inset p.bottom x i d) := by
    ext a
    rw [Set.mem_inter_iff,Set.mem_preimage,Set.mem_inter_iff,← inset_translate]
    apply and_congr_left
    intro ha
    have hb := inset_piece ha
    apply advance hp hx hn hb
    rw [inset,abs_of_nonneg hd,Set.mem_Ico] at ha
    exact ⟨by linarith only [ha.1],by linarith only [ha.2,hd]⟩
  rw [share,he,measureReal_def,measure_preimage_add_right]
  rfl

end Rain
end Harbor
end RankBand
end PMix.Fixed
