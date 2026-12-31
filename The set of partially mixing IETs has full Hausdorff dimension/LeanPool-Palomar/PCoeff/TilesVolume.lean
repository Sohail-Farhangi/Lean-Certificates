module

public import PCoeff.TilesRead
public import PCoeff.MosaicPreserves

/-! # Measuring selected endpoints by their preceding floor -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Tiles

def shade (p : Rows (Fin k)) (x f : Fin k → ℝ) (s : ℝ) (i j : Fin k) :=
  good p x f s ∩ (piece p.bottom x i ∩ piece p.top x j)

theorem shade_meas (p : Rows (Fin k)) (x f : Fin k → ℝ) (s : ℝ) (i j : Fin k) :
    MeasurableSet (shade p x f s i j) :=
  (meas_good ..).inter (measurableSet_Ico.inter measurableSet_Ico)

theorem color_vol (hp : p.Valid) (hx : ∀ i, 0 < x i) (hs : s = p.jump x ⬝ᵥ f)
    (i j : Fin k) : MeasurableSet (colored p x f s i j) ∧
    volume.real (colored p x f s i j) = volume.real (shade p x f s i j) := by
  let G := (· + max s 0) ⁻¹' shade p x f s i j
  have hm : MeasurableSet G := (shade_meas ..).preimage (measurable_id.add_const _)
  have hb : G ⊆ base x := by
    intro a ha
    obtain ⟨b,hb⟩ := (works_iff hp hx hs).mpr ha.1
    exact (start_end hp hx hb).1
  have he : colored p x f s i j = p.iet x ⁻¹' G ∩ base x := by
    ext a
    simp only [colored,mem_ofPred_eq,G,shade,mem_inter_iff,mem_preimage,works_iff hp hx hs]
    tauto
  rw [he]
  have h := Mosaic.raw_preserves hp hx
  refine ⟨(hm.preimage h.measurable).inter measurableSet_Ico,?_⟩
  rw [measureReal_def,← Measure.restrict_apply (hm.preimage h.measurable),
    h.measure_preimage hm.nullMeasurableSet,Measure.restrict_apply hm,inter_eq_self_of_subset_left hb,
    measureReal_def]
  unfold G
  rw [measure_preimage_add_right]

end Tiles

end Traverse
end PMix.Fixed
