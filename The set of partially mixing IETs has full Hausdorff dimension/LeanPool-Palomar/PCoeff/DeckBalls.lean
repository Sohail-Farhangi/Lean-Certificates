module

public import PCoeff.DeckLevel
public import PCoeff.DeckCover

/-! # A ball estimate at every radius for either surviving parameter -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

namespace Pack
variable (D : Pack G C ρ n ι η)

open Radial
variable {d q : ℕ} {x : Space d} {r : ℝ} (V : Plane G d)

open LocalTest
variable [MeasurableSpace (ι ⊕ η)] {μ : Measure (ℕ → ι ⊕ η)} [IsProbabilityMeasure μ]
    {b : Bool} {N : ℕ} {ε : ℝ}

def speed (ρ : ℝ) (n : ℕ) (V : Plane G d) := V.a * n * (ρ/4)

omit [MeasurableSpace (ι ⊕ η)] in
theorem shrinks {w : List (ι ⊕ η)} (hl : ρ/4*m ≤ Boost.count w) :
    exp (-V.a*D.depth w) ≤ exp (-speed ρ n V*m) := by
  have he : (n:ℝ) * (ρ/4*m) ≤ D.depth w :=
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans (by
      exact_mod_cast D.depth_count w)
  apply exp_le_exp.mpr
  unfold speed
  linarith only [mul_le_mul_of_nonneg_left he V.positive.le]

theorem balls {k : ℕ} {A : (ι ⊕ η) → Wedge.Square k}
    {S : Spec A} {T : ℝ} (hc : 0 < C) (ht : tax C ≤ ε * speed ρ n V)
    (hb : Budget D.law μ) (hf : ∀ᵐ ω ∂μ, Clear (Pass S ρ T) b N ω)
    (y : (ℕ → ι ⊕ η) → Space d)
    (hy : ∀ ω m, y ω ∈ V.tile (D.join (readWord b (word ω m))))
    (hr : 0 < r) (hu : r ≤ 1) :
    μ.real {ω | ‖y ω-x‖ ≤ r} ≤
      (exp (tax C*(N+1)) * V.cost) * (r^(d-1) * r^(-ε)) := by
  have ha := V.positive
  have hp := D.pos
  have hn := D.H.pos
  have hv : 0 ≤ tax C := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold tax
    positivity
  obtain ⟨m,hm,hm',hg⟩ := level (by unfold speed; positivity) hv ht hr hu N
  apply le_trans (b := exp (tax C*m) * (V.cost * r^(d-1)))
  · apply D.cover V b m hr hb
    filter_upwards [hf] with ω hω hw
    have hh := (hω m hm 0).2.2
    have hl : ρ/4*m < Boost.count (readWord b (word ω m)) := by
      simpa only [Window.segment,Nat.zero_add] using hh
    exact ⟨(D.shrinks V hl.le).trans hm',_,hy ω m,hw⟩
  have hz := V.cost_nn
  exact (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ V.cost * r^(d-1))).trans_eq
    (by ring)

end Pack

end Deck

end PMix.Fixed
