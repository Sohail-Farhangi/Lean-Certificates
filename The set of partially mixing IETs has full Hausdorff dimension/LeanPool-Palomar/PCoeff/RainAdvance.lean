module

public import PCoeff.RainMove

/-! # Exact passage between two empirical ranks on a common branch -/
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


theorem advance (hp : p.Valid) (hx : ∀ i, 0 < x i) (hn : 0 < n)
    (ha : a ∈ piece p.top x i) (hb : a-d ∈ piece p.top x i) :
    a ∈ tile p x f n d t ↔
      a+p.jump x i ∈ tile p x f n d (t+p.jump f i) := by
  have h₀ := piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx i ha
  have hT : p.iet x a = a+p.jump x i := hp.iet_apply hx ha
  rw [← hT]
  simp only [tile,mem_ofPred_eq,h₀,hp.iet_mapsTo hx h₀,true_and,← cycle_run hp hx hn ha hb]
  apply and_congr_right
  rintro ⟨U,hU,rfl,rfl⟩
  have hv := chart_jump hp hx hU ha
  rw [← hT] at hv
  rw [hv,add_left_inj]

end Rain
end Harbor
end RankBand
end PMix.Fixed
