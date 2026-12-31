module

public import PCoeff.HarborHall
public import PCoeff.RankRun

/-! # Equal-volume superlevel sets at the two ends of a successful segment -/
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


theorem joint (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : Run p x f n d a)
    (hb : Run p x f n d b) (ht : t ∈ base x) :
    rank (p.iet x) n (p.iet x a) (p.iet x t) - rank (p.iet x) n (p.iet x b) (p.iet x t)
      = rank (p.iet x) n a t - rank (p.iet x) n b t := by
  obtain ⟨i,hi⟩ := hp.top_cover ht
  rw [next_rank ha.endpt,next_rank hb.endpt,show p.iet x t = t + p.jump x i from hp.iet_apply hx hi,
    ha.jump hp hx hi,hb.jump hp hx hi]
  ring

theorem restricted_equal (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hG : MeasurableSet G)
    (h : ∀ t ∈ base x, p.iet x t ∈ G ↔ t ∈ F) :
    volume (G ∩ base x) = volume (F ∩ base x) := by
  have he : (p.iet x ⁻¹' G) ∩ base x = F ∩ base x := by
    ext t
    exact and_congr_left (fun ht ↦ h t ht)
  have ht := Mosaic.raw_preserves hp hx
  rw [← Measure.restrict_apply hG,← ht.map_eq,Measure.map_apply ht.measurable hG,
    Measure.restrict_apply (hG.preimage ht.measurable),he]

end Rain
end Harbor
end RankBand
end PMix.Fixed
