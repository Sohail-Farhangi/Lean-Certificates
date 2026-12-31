module

public import PMix.TraceCriterion

/-! # Extending shared values from rational times -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

variable {α : Type*} [TopologicalSpace α] [T2Space α] {f : C.Points → α}

theorem common_orbits
    (vp : ∀ b, MeasurePreserving (C.V.together.move b) ν ν)
    (hc : ∀ᵐ p ∂ν, Continuous (fun t ↦ f (C.V.move t p.1)) ∧
      Continuous (fun t ↦ f (C.V.move t p.2)))
    (he : ∀ᵐ p ∂ν, f p.1 = f p.2) :
    ∀ᵐ p ∂ν, (fun t ↦ f (C.V.move t p.1)) = (fun t ↦ f (C.V.move t p.2)) := by
  have hq : ∀ᵐ p ∂ν, ∀ q : ℚ, f (C.V.move q p.1) = f (C.V.move q p.2) :=
    ae_all_iff.mpr fun q ↦ (vp q).quasiMeasurePreserving.ae he
  filter_upwards [hq,hc] with p hp ht
  exact Rat.denseRange_cast.equalizer ht.1 ht.2 (funext hp)

end PMix.Sectors.Board.Rows
