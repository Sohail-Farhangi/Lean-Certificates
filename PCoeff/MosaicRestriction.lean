module

public import PCoeff.MosaicRaw

/-! # Restriction of the comparison to the pre-tour base -/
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


theorem restrict_miss (hl : Walk p l p) (hp : p.Valid) (hz : ∀ i, 0 < z i)
    (he : x = product ℝ l *ᵥ z) (hf : f = product ℝ l *ᵥ v) (s : ℝ) :
    share (good p z v s)ᶜ (base z) ≤ share (good p x f s)ᶜ (base x) := by
  have hz' : Widths l x z := hl.width_iff.mpr ⟨hz,he⟩
  subst f
  apply measureReal_mono _ (measure_ne_top_of_subset Set.inter_subset_right (by simp [base]))
  intro t ht
  exact ⟨fun hg ↦ ht.1 ((common hl hp hz' ht.2).mp hg),hl.base_subset hp hz' ht.2⟩

include C hs

theorem restrict_size (hl : Walk p l p) (hL : ∀ i j, 0 < product ℝ l i j)
    (hy : y ∈ source p A) (hh : Short H (product ℝ l *ᵥ v)) (i : Fin k)
    (a : List (Fin k)) (ha : a ∈ eligible p v) :
    (a.length:ℝ) ≤ Speed.length (spell H) := by
  have hy' := source_base C hs hy
  have hf := cost_floor (taller hl hs.1 hL (height_nn hy'.1)) a
  rw [hy'.2,one_mul,cost,roof_eq hs.1 ha.2,undo_height hl hs.1,← dotProduct_mulVec] at hf
  have hi := scale_height (C.loop H) hs.1 hy'.1 i
  rw [hy'.2,mul_one] at hi
  exact hf.trans ((hh y hy i).le.trans hi)

end Mosaic

end PMix.Fixed
