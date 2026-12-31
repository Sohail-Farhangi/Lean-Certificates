module

public import PCoeff.MosaicTarget

/-! # Excluding better scores uniformly on the two parameter sets -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)


include C hs hb hw

theorem optimal (hτ : Varied I.b (height p τ))
    (hc : 0 ≤ c) (hbnd : ∀ j, |height p τ j| ≤ c)
    (hD : D = cap A (rate p I.b Z.front A) (R * rate p I.b Z.front A))
    (hn : 0 < n) (hN : D < n) (hN' : 2 * ((1+D)*c) * D < n * δ)
    (hx : x ∈ slice J) (hy : y ∈ source p A)
    (hclear : Clear p I.b (height p τ) D δ (Z.head x))
    (hu : n * u ≤ R) (ht : Z.target n x y u)
    (hd : d ∈ Ioo (0:ℝ) u) (f : Space k) : ¬ Wins (Z.gap n) d x y f := by
  have hr := gap_bound C I.axis (Z.grow n) (Z.form n) hn
  have hp := Z.period_one C hx
  have hp' := zero_lt_one.trans_le hp
  have : NeZero k := C.ne
  have hR : 0 ≤ rate p I.b Z.front A :=
    nonneg_of_mul_nonneg_left ((Speed.length_pos _).le.trans hr) (by exact_mod_cast hn)
  have hu' : u * Speed.length (spell (Z.gap n)) ≤ R * rate p I.b Z.front A := by
    refine (mul_le_mul_of_nonneg_left hr (hd.1.trans hd.2).le).trans ?_
    rw [mul_comm _ (n:ℝ),← mul_assoc,mul_comm u]
    exact mul_le_mul_of_nonneg_right hu hR
  have he : period p I.b (Z.sized n x) = period p I.b (Z.head x) :=
    period_stretch (rail_of I.axis) _ _
  exact best C hs hb hw Z.pad I.axis Z.pos (Z.sized_pos C hx n) (Z.actual n x)
    hx hy hu' hr hD (by rwa [he])
    (by rw [he]; exact hN.trans_le (le_mul_of_one_le_right (Nat.cast_nonneg _) hp))
    (by rw [he]; exact (span_stretch hp' (Z.head_pos C hx _) hn).2)
    hc hbnd hτ.1 (clear_stretch (rail_of I.axis) hclear hτ.1 _) hN' (Z.equation ht) hd

end Bridge

end Mosaic

end PMix.Fixed
