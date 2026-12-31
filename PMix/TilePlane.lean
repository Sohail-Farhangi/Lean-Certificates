module

public import PMix.SeamFlows

/-! # Planar coordinates of the suspension -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem read_meas : Measurable C.read :=
  (C.mtop.comp measurable_subtype_coe.fst).subtype_coe.prodMk measurable_subtype_coe.snd

theorem read_inj : Function.Injective C.read := by
  intro p q hh
  have he : C.top p.val.1 = C.top q.val.1 := Subtype.ext (congrArg Prod.fst hh)
  exact Subtype.ext (Prod.ext (C.top.injective he) (congrArg (fun x : ℝ × ℝ ↦ x.2) hh))

theorem std : StandardBorelSpace C.Points := by
  have := strip_std B.w
  exact C.up_regular.strip.standardBorel

theorem embed : MeasurableEmbedding C.read := by
  have := C.std
  exact C.read_meas.measurableEmbedding C.read_inj

/-- Lebesgue area in the common planar coordinates, without renormalizing. -/
def area : Measure C.Points := volume.comap C.read

theorem area_apply (s : Set C.Points) : C.area s = volume (C.read '' s) :=
  C.embed.comap_apply volume s

end Rows
end Board
end PMix.Sectors
