module

public import PMix.BundleGlue
public import PMix.BundleRead

/-! # Joint Borel coding for the horizontal flow -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.RoofMap Set MeasureTheory Filter
open scoped Matrix Topology Fin.CommRing
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

namespace Canopy
variable [NeZero n] (M : Canopy Ω n)

theorem horizontal_field : RoofMap.Field (fun u ↦ (M.gear u).board.acrossMap) M.rcode :=
  ⟨M.glued,M.unglued,fun _ h ↦ along M.widths (Measurable.fst h)⟩

variable (p : ∀ u, (M.rows u).Points)

theorem code_swap : (Measurable fun u ↦ (M.rows u).read (p u)) ↔
    Coded (liftCode M.rcode) (fun u ↦ ((M.rows u).swap.symm (p u)).val) := by
  rw [M.code_read]
  have ht : Measurable (fun z : (Fin (n+1) × ℝ) × ℝ ↦ ((z.1.1,z.2),z.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  constructor
  · intro h
    have hm := ht.comp (show Measurable (fun u ↦ liftCode M.wcode u (p u).val) from h)
    exact hm
  intro h
  have hm := ht.comp (show Measurable
    (fun u ↦ liftCode M.rcode u ((M.rows u).swap.symm (p u)).val) from h)
  exact hm

theorem read_across (hp : Measurable fun u ↦ (M.rows u).read (p u))
    {t : Ω → ℝ} (ht : Measurable t) :
    Measurable fun u ↦ (M.rows u).read ((M.rows u).H.move (t u) (p u)) := by
  apply (M.code_swap _).mpr
  simp only [Board.Rows.H,realize_time,Equiv.symm_apply_apply]
  exact M.horizontal_field.motion (fun u ↦ (M.rows u).swap.symm (p u)) ((M.code_swap p).mp hp) ht

end Canopy
end PMix.Reversal.Figure
