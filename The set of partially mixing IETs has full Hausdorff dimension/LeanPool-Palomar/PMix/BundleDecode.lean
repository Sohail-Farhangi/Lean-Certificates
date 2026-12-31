module

public import PMix.BundleRead

/-! # Borel decoding at arbitrary, possibly out-of-range coordinates -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.RoofMap Set MeasureTheory Filter
open scoped Matrix Topology Fin.CommRing
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

namespace Canopy
variable [NeZero n] (M : Canopy Ω n)

open Board.Rows
variable {x y : Ω → ℝ}

theorem wrap_base (hx : Measurable x) :
    Measurable fun u ↦ (basePoint (B := (M.gear u).board) (x u)).val := by
  have hw : Measurable fun u ↦ (M.gear u).board.W := by
    change Measurable fun u ↦ ∑ i, M.w u i
    exact Finset.measurable_fun_sum _ (fun i _ ↦ M.widths i)
  have he (u) : (basePoint (B := (M.gear u).board) (x u)).val =
      if x u ∈ Ico 0 (M.gear u).board.W then x u else 0 := by
    simp only [basePoint]
    split <;> rfl
  simp only [he]
  exact Measurable.ite ((measurableSet_le measurable_const hx).inter
    (measurableSet_lt hx hw)) hx measurable_const

theorem wrap (hx : Measurable x) (hy : Measurable y) :
    Measurable fun u ↦ (M.rows u).read ((M.rows u).put (x u) (y u)) := by
  let p u := (M.rows u).top.symm (basePoint (B := (M.gear u).board) (x u))
  have hp : Coded M.wcode p := by
    apply (M.code_top p).mp
    simp only [p,Equiv.apply_symm_apply]
    exact M.wrap_base hx
  have he (u) : (M.rows u).put (x u) (y u) =
      (M.rows u).upMap.project (p u,y u) := by
    rw [put,Drawing.put,realize_coord]
    rfl
  simp only [he]
  exact (M.code_read _).mpr (M.vertical_field.projection (fun u ↦ (p u,y u))
    (Measurable.prodMk hp hy))

end Canopy
end PMix.Reversal.Figure
