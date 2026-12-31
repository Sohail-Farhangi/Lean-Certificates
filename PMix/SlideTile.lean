module

public import PMix.TileInvariant

/-! # Vertical motion before a roof or base crossing -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

def label (p : C.Points) := p.val.1.val.1
def ht (p : C.Points) := p.val.2
def tile (i : Fin (n+1)) := {p : C.Points | C.label p = i}

theorem mlabel : Measurable C.label :=
  (measurable_subtype_coe.comp measurable_subtype_coe.fst).fst

theorem mht : Measurable C.ht := measurable_subtype_coe.snd

theorem mtile (i : Fin (n+1)) : MeasurableSet (C.tile i) :=
  C.mlabel (measurableSet_singleton i)

theorem ht_in (p : C.Points) : C.ht p ∈ Ico 0 (B.r (C.label p)) := p.property

theorem rise (p : C.Points) (t : ℝ) (h : C.ht p + t ∈ Ico 0 (B.r (C.label p))) :
    C.label (C.V.move t p) = C.label p ∧ C.ht (C.V.move t p) = C.ht p + t := by
  have he : C.V.move t p = (⟨(p.val.1,C.ht p+t),h⟩ : C.Points) := by
    rw [V,RoofMap.realize_time]
    exact C.upMap.project_val (⟨(p.val.1,C.ht p+t),h⟩ : C.Points)
  rw [he]
  exact ⟨rfl,rfl⟩

end PMix.Sectors.Board.Rows
