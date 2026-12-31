module

public import PCoeff.MosaicBetter

/-! # The optimality of the single-lap score -/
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


include C hs hb hw

theorem best (hl : Pad p w l) (h : Axis p o w U V)
    (hL : ∀ i j, 0 < product ℝ l i j)
    (hz : ∀ i, 0 < z i) (he : scene H x = product ℝ l *ᵥ z)
    (hx : x ∈ slice J) (hy : y ∈ source p A)
    (hM : u * Speed.length (spell H) ≤ M) (hR : Speed.length (spell H) ≤ R*n)
    (hD : D = cap A R M)
    (hp : 0 < period p w z) (hn : D < n * period p w z)
    (ht : 2 * (n * period p w z) ≤ z w)
    (hc : 0 ≤ c) (hτ : ∀ j, |height p τ j| ≤ c) (h0 : height p τ w = 0)
    (hclear : Clear p w (height p τ) D δ z)
    (hN : 2 * ((1+D)*c) * D < n * δ)
    (hu : penalty p o w z (undo l y) = u * (height p y ⬝ᵥ scene H x))
    (hd : d ∈ Ioo (0:ℝ) u) (hh : Wins H d x y f) : False := by
  have : NeZero k := C.ne
  have hd' := (mul_le_mul_of_nonneg_right hd.2.le (Speed.length_pos _).le).trans hM
  have hf : ∃ v, f = product ℝ l *ᵥ v := ⟨undo l f,(cancel hl.walk f).symm⟩
  obtain ⟨v,rfl⟩ := hf
  have Hc := restrict_close C hs hb hw hl.walk hL hz he hx hy hd.1.le hh hd' hR
  rw [← hD] at Hc
  obtain ⟨m,hm,hv,_,hZ⟩ := Hc.identify (rail_of h) hz hp hn ht hc hτ h0 hclear hN
  apply not_better C hs hx hy hd.2 hh
  have ha := mul_pos (hd.1.trans hd.2) (area_pos C hs H hx hy)
  rw [← hu] at ha
  rw [← hu,he,hl.exact_loss h hz hm hZ hv]
  exact le_mul_of_one_le_left ha.le (by exact_mod_cast hm)

end Mosaic

end PMix.Fixed
