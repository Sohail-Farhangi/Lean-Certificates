module
public import Revision.XIJoin
public import Revision.XIDerive
public import Revision.XIOther

/-! A contact with the newly merged coordinate uses the sum of the two original normal relations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [DecidableEq I]

omit [DecidableEq I] in
theorem wall_swap (m : I → ℕ) (l s : I) (p : M I) (h : wall l s ∣ transverse m l s p) :
    wall s l ∣ transverse m s l p := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,?_⟩
  simpa only [wall,transverse,neg_sub,← neg_mul] using congrArg Neg.neg hr

theorem pair_left {b t : Rest i} (h : Regular g w m p)
    (ht : t ≠ b) (hi : w i = 0) (hb : w b.val = 0) (hw : w t.val = 0) :
    wall b t ∣ transverse (joined m i b 0) b t (meetAt i b p) := by
  have hu := map_dvd (meetAt i b) (h.collision i _ (Ne.symm t.property) hi hw)
  have hv := map_dvd (meetAt i b) (h.collision b.val _ (Subtype.val_injective.ne ht.symm) hb hw)
  rw [wall,map_sub,meet_X,meet_X,pinch_i,pinch_val] at hu
  rw [wall,map_sub,meet_X,meet_X,pinch_val,pinch_val] at hv
  rw [wall]
  convert dvd_add hu hv using 1
  simp only [transverse,joined_main,joined_else m ht,meet_partial,ht,↓reduceIte,
    Nat.cast_add,Nat.cast_zero,map_sub,map_mul,map_natCast]
  ring


end Katznelson.Substitutions
end
