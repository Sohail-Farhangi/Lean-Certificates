module

public import PCoeff.RearRow

/-! # Evolution at the seams of a two-sided bundle history -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

open PMix.Fixed PMix.Fixed.Beds PMix.Fixed.Radial
variable {π : Equiv.Perm (Fin (n+2))} (C : Channeled π) (O : Origin C.row)
  {a p u : ℝ} {ι : Type} [Fintype ι]

open PMix.Fixed.Tape
namespace Rear
variable (B : Fixed.Absolute.Frame C.row) (Y : ℤ → Parcel C)


set_option maxHeartbeats 500000 in
theorem step (i : ℤ) :
    ∃ t : ℝ, 0 < t ∧ row C B Y (i+1) = t • (row C B Y i ᵥ* act C B (Y i)) := by
  let z := (C.spot (unroll Y) (seam Y i)).z
  let w := (Y i).word
  have hz : z ∈ Suspend.baseSet C.row :=
    source_base C.cut C.standard (C.spot (unroll Y) (seam Y i)).rear
  let c := Suspend.total C.row (Suspend.undo (spell w) z)
  have ht : 0 < c := zero_lt_one.trans_le
    (hz.2.ge.trans (Suspend.total_mono (C.cut.loop w) C.standard.1 hz.1))
  have he : (C.spot (unroll Y) (seam Y (i+1))).z =
      c⁻¹ • Suspend.undo (spell w) z := by
    have hh := past_word C.cut C.standard (unroll Y) (seam Y i) (Y i).len
    rw [unroll_block,← seam_step] at hh
    exact hh.symm
  have hf : row C B Y i ᵥ* act C B (Y i) =
      (Suspend.height C.row z ᵥ* product ℝ (spell w)) ᵥ* B.inc := by
    rw [act,Fixed.Absolute.Frame.down,← vecMul_vecMul,← vecMul_vecMul,basic]
  refine ⟨_,inv_pos.mpr ht,?_⟩
  rw [hf,row,he]
  change Suspend.row C.row (_ • _) ᵥ* B.inc = _
  rw [map_smul,smul_vecMul,← Suspend.undo_height (C.cut.loop w) C.standard.1]
  rfl

end Rear

end PMix.Lineage
