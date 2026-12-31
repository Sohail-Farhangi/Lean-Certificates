module

public import PMix.BundleUp

/-! # Reading a vertical motion in common planar coordinates -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.RoofMap Set MeasureTheory Filter
open scoped Matrix Topology Fin.CommRing
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

namespace Canopy
variable [NeZero n] (M : Canopy Ω n)

variable (p : ∀ u, (M.rows u).Points)

theorem code_read : (Measurable fun u ↦ (M.rows u).read (p u)) ↔
    Coded (liftCode M.wcode) (fun u ↦ (p u).val) := by
  constructor
  · intro h
    have hx := (M.code_top (fun u ↦ (p u).val.1)).mp h.fst
    exact Measurable.prodMk hx h.snd
  intro h
  exact ((M.code_top (fun u ↦ (p u).val.1)).mpr (Measurable.fst h)).prodMk (Measurable.snd h)

theorem read_up (hp : Measurable fun u ↦ (M.rows u).read (p u))
    {t : Ω → ℝ} (ht : Measurable t) :
    Measurable fun u ↦ (M.rows u).read ((M.rows u).V.move (t u) (p u)) := by
  apply (M.code_read _).mpr
  simp only [Board.Rows.V,realize_time,Equiv.refl_symm,Equiv.refl_apply]
  exact M.vertical_field.motion p ((M.code_read p).mp hp) ht

end Canopy
end PMix.Reversal.Figure
