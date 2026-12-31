module

public import PMix.TileInterior
public import PMix.TileInvariant

/-! # The diagonal conclusion for the concrete suspension -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem measurable_eq : MeasurableEq C.Points := by
  constructor
  rw [show Set.diagonal C.Points = {z : C.Points × C.Points | C.read z.1 = C.read z.2}
    from Set.ext fun _ ↦ C.read_inj.eq_iff.symm]
  exact measurableSet_eq_fun (C.read_meas.comp measurable_fst) (C.read_meas.comp measurable_snd)

theorem graph_law [Countable K] {ν : Measure (C.Points × C.Points)} [IsFiniteMeasure ν]
    (hm : ν.map Prod.snd ≪ C.area)
    (hp : ∀ a, MeasurePreserving (Prod.map (C.H.move a) (C.H.move a)) ν ν)
    (vp : ∀ b, MeasurePreserving (Prod.map (C.V.move b) (C.V.move b)) ν ν)
    {F : ℕ → C.Points → C.Points} (hf : ∀ n, Measurable (F n))
    (hc : ∀ᵐ p ∂ν, ∃ n, p.2 = F n p.1) :
    ∀ᵐ p ∂ν, p.1 = p.2 := by
  have := C.measurable_eq
  have hq : QuasiMeasurePreserving Prod.snd ν C.area := ⟨measurable_snd,hm⟩
  exact Motion.graph_law C.H C.V C.chart C.horizontal_meas C.vertical_meas hp vp hf hc
    (hq.ae C.interior_ae)

end Rows
end Board
end PMix.Sectors
