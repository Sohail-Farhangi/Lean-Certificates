module

public import PMix.BundleStrip

/-! # A Borel family of vertical base exchanges -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.RoofMap Set MeasureTheory Filter
open scoped Matrix Topology Fin.CommRing
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

namespace Canopy
variable [NeZero n] (M : Canopy Ω n)

theorem code_top (p : ∀ u, Strip (M.w u)) :
    (Measurable fun u ↦ ((M.rows u).top (p u)).val) ↔ Coded M.wcode p := by
  constructor
  · intro hm
    exact M.split_at (M.ends (reversal n).top) hm
      (fun u ↦ (M.rows u).left _ ((M.rows u).top (p u)).property) p (fun _ ↦ rfl)
  intro h
  have hi : Measurable (fun u ↦ (p u).val.1) := Measurable.fst h
  exact (along (M.ends (reversal n).top) hi).add (Measurable.snd h)

theorem code_bottom (p : ∀ u, Strip (M.w u)) :
    (Measurable fun u ↦ ((M.rows u).bottom (p u)).val) ↔ Coded M.wcode p := by
  constructor
  · intro hm
    exact M.split_at (M.ends (reversal n).bottom) hm
      (fun u ↦ (M.rows u).right _ ((M.rows u).bottom (p u)).property) p (fun _ ↦ rfl)
  intro h
  have hi : Measurable (fun u ↦ (p u).val.1) := Measurable.fst h
  exact (along (M.ends (reversal n).bottom) hi).add (Measurable.snd h)

theorem vertical_field : RoofMap.Field (fun u ↦ (M.rows u).upMap) M.wcode := by
  constructor
  · intro p h
    apply (M.code_top _).mp
    simp only [Board.Rows.enter]
    exact (M.code_bottom p).mpr h
  · intro p h
    apply (M.code_bottom _).mp
    have he (u) : (M.rows u).bottom ((M.rows u).upMap.base.symm (p u)) =
        (M.rows u).top (p u) :=
      (M.rows u).bottom.apply_symm_apply _
    simp only [he]
    exact (M.code_top p).mpr h
  exact fun _ h ↦ along M.heights (Measurable.fst h)

end Canopy
end PMix.Reversal.Figure
