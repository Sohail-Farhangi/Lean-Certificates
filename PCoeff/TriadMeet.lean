module

public import PCoeff.TriadLoop

/-! # A three-point patch from a singleton intersection of moving sets -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Triad
open PMix.Sectors
open scoped Classical
variable {X Γ : Type*} {g : Γ → X → X} {U V W : Set X} {a b c x y z : X}
  {e f : Equiv.Perm X} {n : ℕ}


theorem meet (hm : Moves g) (he : Acts g e) (hf : Acts g f)
    (ha : e z ≠ z) (hb : f z ≠ z)
    (h : ∀ a, e a ≠ a → f a ≠ a → a = z) :
    ({z,e z,f z} : Set X) ∈ patches g 3 := by
  have h₁ : f (e z) = e z := by_contra fun hn ↦ ha (h _ (moved ha) hn)
  have h₂ : e (f z) = f z := by_contra fun hn ↦ hb (h _ hn (moved hb))
  have h₃ : e (f.symm z) = f.symm z := by_contra fun hn ↦
    hb (f.symm_apply_eq.mp (h _ hn (inv_moved hb))).symm
  have h₄ : f (e.symm z) = e.symm z := by_contra fun hn ↦
    ha (e.symm_apply_eq.mp (h _ (inv_moved ha) hn)).symm
  have h₅ : e z ≠ f z := fun hh ↦ hb (e.injective (hh.trans h₂.symm)).symm
  refine three_patch (e:=loop e f) hm (((hf.symm.trans he.symm hm).trans hf hm).trans he hm)
    ?_ ?_ ?_ ha.symm hb.symm h₅ (loop_fix h)
  · simp only [loop,Equiv.trans_apply,symm_fix h₃,Equiv.apply_symm_apply]
  · simp only [loop,Equiv.trans_apply,symm_fix h₁,Equiv.symm_apply_apply,h₂]
  simp only [loop,Equiv.trans_apply,Equiv.symm_apply_apply,h₄,Equiv.apply_symm_apply]

end Triad

end PMix.Fixed
