module

public import PMix.TileDiagonal

/-! # The countable displacement criterion -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


theorem countable_graphs {ν : Measure (C.Points × C.Points)}
    {D : Set (ℝ × ℝ)} (hD : D.Countable)
    (hd : ∀ᵐ p ∂ν, C.read p.2 - C.read p.1 ∈ D) :
    ∃ F : ℕ → C.Points → C.Points, (∀ n, Measurable (F n)) ∧
      ∀ᵐ p ∂ν, ∃ n, p.2 = F n p.1 := by
  obtain ⟨d,h⟩ := Set.countable_iff_exists_subset_range.mp hD
  obtain ⟨f,hf,he⟩ := C.embed.exists_measurable_extend measurable_id (fun _ ↦ ⟨C.put 0 0⟩)
  refine ⟨fun i z ↦ f (C.read z + d i),fun i ↦ hf.comp (C.read_meas.add measurable_const),?_⟩
  filter_upwards [hd] with p hp
  obtain ⟨j,hj⟩ := h hp
  refine ⟨j,?_⟩
  rw [hj,add_sub_cancel]
  exact (congrFun he p.2).symm

theorem offset_law [Countable K] {ν : Measure (C.Points × C.Points)} [IsFiniteMeasure ν]
    (hm : ν.map Prod.snd ≪ C.area)
    (hp : ∀ a, MeasurePreserving (Prod.map (C.H.move a) (C.H.move a)) ν ν)
    (vp : ∀ b, MeasurePreserving (Prod.map (C.V.move b) (C.V.move b)) ν ν)
    {D : Set (ℝ × ℝ)} (hD : D.Countable)
    (hd : ∀ᵐ p ∂ν, C.read p.2 - C.read p.1 ∈ D) :
    ∀ᵐ p ∂ν, p.1 = p.2 := by
  obtain ⟨_,hf,hc⟩ := C.countable_graphs hD hd
  exact C.graph_law hm hp vp hf hc

end Rows
end Board
end PMix.Sectors
