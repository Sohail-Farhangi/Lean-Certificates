module
public import Revision.RTheoremB
public import Revision.XPGOrder

/-! The distinguished slot and the literal involution in §14; the third power kills the companion SU(3) rotation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack.Star
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Hull Hull.Motion CentralShift DualGraph Drive Lifting
open scoped Matrix.Norms.L2Operator Tower.Chain
variable {n : ℕ}

def token : Token := stop + stop + stop
abbrev slot : Slot := (0,0)
def read (i : Fin n) (x : X n) : Mat 2 := (x.2 i slot).1.val

theorem read_cont (i : Fin n) : Continuous (read i) :=
  continuous_subtype_val.comp ((continuous_apply slot).comp
    ((continuous_apply i).comp continuous_snd)).fst

theorem slot_flip :
    sign token slot = (centre 2,1) := by
  have ha : (centre 2)^2 = 1 := scalar_pow _ _ _
  have hb : (centre 3)^3 = 1 := scalar_pow _ _ _
  have he : sign token slot = (CentralShift.pivot 2)^3 := by
    simp [token,slot,sign,stop]
  rw [he]
  apply Prod.ext
  · change ((centre 2)^3) = centre 2
    rw [pow_succ, ha, one_mul]
  · exact hb

theorem rest_fixed (j : Slot) (h : j ≠ slot) : sign token j = 1 := by
  simp [token,sign,stop,show j ≠ (0,0) from h]

theorem negate (i : Fin n) (x : X n) :
    read i ((J i token).home x) = -read i x := by
  change (((key i token * x.2) i slot).1.val) = _
  rw [Pi.mul_apply,key,single_same,Pi.mul_apply,slot_flip]
  ext r s
  change (centre 2 * (x.2 i slot).1).val r s = - (x.2 i slot).1.val r s
  rw [CentralShift.act,Palette.half,neg_one_mul]

theorem loaded_flip {c : State n} (h : Loaded c) {i : Fin n} (hi : i.val + 1 = n) :
    c.2 (i,token) = J i token := by
  simp only [token,h.hom,h.fixed i hi,J_add]

end Katznelson.Stack.Star
end
