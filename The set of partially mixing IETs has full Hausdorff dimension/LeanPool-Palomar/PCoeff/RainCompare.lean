module

public import PCoeff.RankRun
public import PCoeff.FogTip

/-! # Comparison of real and empirical terminal widths -/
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


open Prism.Hinge.Strand

theorem terminals (hp : p.Valid) (hx : ∀ i, 0 < x i) (hu : Run p x f n d a)
    (ht : Terminal p.top i) (hb : Terminal p.bottom j) :
    rank (p.iet x) n a (position p.top x i) = (∑ m, f m) - f i ∧
    rank (p.iet x) n a (position p.bottom x j) + band a d (position p.bottom x j) =
      (∑ m, f m) - f j := by
  rw [hu.left hp hx,← next_rank hu.endpt]
  obtain ⟨U,h,rfl,rfl⟩ := hu
  rw [(chart_left hp hx h j).2]
  exact ⟨eq_sub_of_add_eq (ht.total hp.1 (fun m ↦ (hp.2.2 m).1) _),
    eq_sub_of_add_eq (hb.total hp.2.1 (fun m ↦ (hp.2.2 m).2) _)⟩

theorem comparison (hp : p.Valid) (hx : ∀ i, 0 < x i) (hu : Run p x f n d a)
    (ht : Terminal p.top i) (hb : Terminal p.bottom j) (hd : 0 ≤ d) :
    (x j ≤ x i → f j ≤ f i) ∧
    (x i ≤ x j → f i ≤ f j + band a d (position p.bottom x j)) := by
  obtain ⟨h₁,h₂⟩ := terminals hp hx hu ht hb
  have h₃ := ht.total hp.1 (fun m ↦ (hp.2.2 m).1) x
  have h₄ := hb.total hp.2.1 (fun m ↦ (hp.2.2 m).2) x
  constructor
  · intro h
    have hl := rank_mono (p.iet x) n a (show position p.top x i ≤ position p.bottom x j by
      linarith only [h₃,h₄,h])
    linarith only [h₁,h₂,hl,band_nn hd a (position p.bottom x j)]
  intro h
  have hl := rank_mono (p.iet x) n a (show position p.bottom x j ≤ position p.top x i by
    linarith only [h₃,h₄,h])
  linarith only [h₁,h₂,hl]

end Rain
end Harbor
end RankBand
end PMix.Fixed
