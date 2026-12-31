module

public import PCoeff.MosaicRestriction

/-! # Fixed bounds for a long gap with a small deficit -/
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


def cap (A : List (Arrow (Fin k))) (R M : ℝ) :=
  max R (max (Speed.length A * M) (Speed.length A * (M + Speed.length A * M)))

include C hs hb hw

theorem raw_missed (hx : x ∈ slice J) (hy : y ∈ source p A)
    (hu : 0 ≤ u) (hh : Wins H u x y f) (hM : u * Speed.length (spell H) ≤ M) :
    share (good p (scene H x) f (p.jump (scene H x) ⬝ᵥ f))ᶜ (base (scene H x)) ≤
      Speed.length A * (M + Speed.length A * M) := by
  have hy' := source_base C hs hy
  have hm := missed hs.1 (scene_pos C H hx) hy'.1 (source_floor C hs hy) f
    (p.jump (scene H x) ⬝ᵥ f)
  rw [hy'.2,one_mul] at hm
  rw [← inv_mul_le_iff₀ (inv_pos.mp (fee_pos C))]
  exact hm.trans (add_le_add ((raw_loss C hs hx hy hu hh).trans hM)
    ((raw_drift C hs hb hw hx hy hu hh).trans
      (mul_le_mul_of_nonneg_left hM (inv_pos.mp (fee_pos C)).le)))

theorem restrict_close (hl : Walk p l p) (hL : ∀ i j, 0 < product ℝ l i j)
    (hz : ∀ i, 0 < z i) (he : scene H x = product ℝ l *ᵥ z)
    (hx : x ∈ slice J) (hy : y ∈ source p A)
    (hu : 0 ≤ u) (hh : Wins H u x y (product ℝ l *ᵥ v))
    (hM : u * Speed.length (spell H) ≤ M) (hR : Speed.length (spell H) ≤ R*n) :
    Close p z v (p.jump (scene H x) ⬝ᵥ (product ℝ l *ᵥ v)) (cap A R M) n := by
  have : NeZero k := C.ne
  refine ⟨by rw [he,transport_jump hl hs.1],?_,?_,?_⟩
  · exact ((raw_drift C hs hb hw hx hy hu hh).trans
      (mul_le_mul_of_nonneg_left hM (inv_pos.mp (fee_pos C)).le)).trans
        (le_max_of_le_right (le_max_left _ _))
  · exact ((restrict_miss hl hs.1 hz he rfl _).trans
      (raw_missed C hs hb hw hx hy hu hh hM)).trans (le_max_of_le_right (le_max_right _ _))
  intro a ha
  exact ((restrict_size C hs hl hL hy hh.1 0 a ha).trans hR).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))

end Mosaic

end PMix.Fixed
