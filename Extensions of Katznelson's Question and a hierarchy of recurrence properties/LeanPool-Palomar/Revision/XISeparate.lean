module
public import Revision.XIJoin
public import Revision.XIDerive
public import Revision.XIOther

/-! An unrelated collision descends under identification of the first pair. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [DecidableEq I]
theorem independent_pair {b s t : Rest i} {k : ℕ} (h : Regular g w m (wall i b.val ^ k*p))
    (hs : s ≠ b) (ht : t ≠ b) (he : s ≠ t) (hu : w s.val = 0) (hv : w t.val = 0) :
    wall s t ∣ transverse (joined m i b 0) s t (meetAt i b p) := by
  have he' := Subtype.val_injective.ne he
  have hk := away_collision he' s.property (Subtype.val_injective.ne hs)
    t.property (Subtype.val_injective.ne ht) (Ne.symm b.property) k (h.collision _ _ he' hu hv)
  have hq := map_dvd (meetAt i b) hk
  rw [wall,map_sub,meet_X,meet_X,pinch_val,pinch_val] at hq
  simp only [wall,transverse,joined_else m hs,joined_else m ht,meet_partial,hs,ht,
    ↓reduceIte,add_zero]
  simpa only [transverse,map_sub,map_mul,map_natCast] using hq


end Katznelson.Substitutions
end
