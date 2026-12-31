module

public import PMix.VariationSlide
public import PMix.VariationMarginal

/-! # The displacement chart on pairs -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory Filter PMix.Variation
open scoped Topology
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


def delta (p : C.Pair) := C.read p.2 - C.read p.1
def address (p : C.Pair) : Graph := (C.delta p,C.read p.1)

theorem mdelta : Measurable C.delta :=
  (C.read_meas.comp measurable_snd).sub (C.read_meas.comp measurable_fst)

theorem address_embed : MeasurableEmbedding C.address := by
  have := C.std
  have hm : Measurable C.address := C.mdelta.prodMk (C.read_meas.comp measurable_fst)
  apply hm.measurableEmbedding
  intro p q he
  have hf : C.read p.1 = C.read q.1 := congrArg Prod.snd he
  have hg : C.read p.2 - C.read p.1 = C.read q.2 - C.read q.1 := congrArg Prod.fst he
  rw [hf] at hg
  exact Prod.ext (C.read_inj hf) (C.read_inj (sub_left_inj.mp hg))

theorem address_ac {ν : Measure C.Pair} (hm : ν.map Prod.fst ≪ C.area)
    {D : Set Plane} (hD : D.Countable) (hd : ∀ᵐ p ∂ν, C.delta p ∈ D) :
    ν.map C.address ≪ (ν.map C.delta).prod volume := by
  apply discrete_ac C.mdelta (C.read_meas.comp measurable_fst) _ hD hd
  rw [← Measure.map_map C.read_meas measurable_fst]
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply C.read_meas hs]
  apply hm
  rw [C.area_apply]
  exact measure_mono_null (image_preimage_subset C.read s) hz

end Rows
end Board
end PMix.Sectors
