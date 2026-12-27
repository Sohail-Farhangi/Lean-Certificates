module
public import Revision.XIPrime
public import Revision.XIFirst

/-! Merge one of the coordinates with another, identifying the quotient ring by the pair equation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

abbrev Rest (i : I) := {l : I // l ≠ i}

variable [DecidableEq I]
def pinch (i : I) (b : Rest i) (l : I) : Rest i :=
  if h : l = i then b else ⟨l,h⟩

theorem pinch_i (b : Rest i) : pinch i b i = b := by simp [pinch]

theorem pinch_val (b l : Rest i) : pinch i b l.val = l := by simp [pinch,l.property]

def meetAt (i : I) (b : Rest i) : M I →ₐ[ℚ] M (Rest i) := rename (pinch i b)

theorem meet_X (b : Rest i) (l : I) :
    meetAt i b (X l) = X (pinch i b l) := rename_X _ _

theorem meet_atX (b : Rest i) (l : I) (f : R) :
    meetAt i b (atX l f) = atX (pinch i b l) f := by rw [on_atX,meet_X]; rfl

theorem meet_wall (b : Rest i) : meetAt i b (wall i b.val) = 0 := by
  rw [wall,map_sub,meet_X,meet_X,pinch_i,pinch_val,sub_self]

theorem meet_zero (b : Rest i) :
    meetAt i b p = 0 ↔ wall i b.val ∣ p := by
  refine ⟨?_,?_⟩
  · have he : (rename (R:=ℚ) (@Subtype.val _ (fun l => l ≠ i))).comp (meetAt i b)
        = diagonal i b.val := by
      ext l
      rw [AlgHom.comp_apply,meet_X,rename_X,diagonal,rename_X]
      by_cases e : l = i <;> simp [pinch,merge,e]
    intro h
    rw [zero_on_wall,←he,AlgHom.comp_apply,h,map_zero]
  rintro ⟨u,rfl⟩
  rw [map_mul,meet_wall,zero_mul]

theorem meet_plug (b : Rest i) (f : R) (p : M I) :
    meetAt i b (plug f p) = plug f (meetAt i b p) := by
  have he : (meetAt i b).comp (plug f) = (plug f).comp (meetAt i b) := by
    ext
    simp only [AlgHom.comp_apply,plug_X,meet_X,meet_atX]
  exact DFunLike.congr_fun he p


end Katznelson.Substitutions
end
