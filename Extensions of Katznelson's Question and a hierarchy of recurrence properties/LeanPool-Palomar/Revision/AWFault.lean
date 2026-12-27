module
public import Revision.AWSupport

/-! Failure is impossible on constant systems. Otherwise any nonzero pivot yields another failing system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
variable {Z : Process} {M : Mean Key}

theorem constant (f : Field Z) : CauchyTest M (fun _ => f) := by
  have hh (α : Weight) (x : Key) : (blend α (fun _ => f) x).vec = (f x).vec := by
    change (Disk.blend α (fun _ => f x)).vec = _
    rw [Disk.blend_vec,avg_const]
  intro ε he
  refine ⟨0,fun _ _ _ _ _ _ => ?_⟩
  have hv (α β : Weight) (x : Key) : (diff (fun _ => f) α β x).vec = 0 := by
    change (Disk.gap (blend α (fun _ => f) x) (blend β (fun _ => f) x)).vec = _
    rw [Disk.gap_vec,hh,hh,sub_self,smul_zero]
  simp only [gram,hv,inner_zero_left,M.const]
  exact he

def Fault (Z : Process) : Set (Set Col) := {F |
  0 ∈ F ∧ F.Finite ∧ (∀ q ∈ F, Normal q) ∧
  ∃ (L : Mean Key) (l : Track Z), Fit F l ∧ ¬ CauchyTest L (evaluate l)}

theorem nontrivial {F : Set Col} (h : F ∈ Fault Z) :
    F.Finite ∧ (∀ a ∈ F, Normal a) ∧ ∃ p ∈ F, p ≠ 0 := by
  obtain ⟨_,hf,hn,m,l,hh,hs⟩ := h
  refine ⟨hf,hn,?_⟩
  by_contra! hn'
  have ht : Fit {0} l := fun u hu => hn' _ (hh _ hu)
  have he : evaluate l = fun _ => evaluate l 0 := funext (base l ht)
  rw [he] at hs
  exact hs (constant _)

theorem again {F : Set Col} (h : F ∈ Fault Z) (p : Col) (_ : p ∈ F) (hp : p ≠ 0) :
    ∃ G ∈ Fault Z, Next F p G := by
  obtain ⟨hz,_,hn,m,l,hh,hs⟩ := h
  obtain ⟨f,w,hw,he⟩ := factor p l hh
  have hn' : ¬ (pivot p w).liftOK m := by
    intro hok
    apply hs
    rw [funext he]
    exact (pivot p w).cauchy hok f
  unfold Move.liftOK at hn'
  push Not at hn'
  obtain ⟨y,R,hR⟩ := hn'
  refine ⟨_,⟨Or.inl rfl,finite_support _,norms _,R.law m,
    normalized (bracket p w y),fit_self _,?_⟩,descends hn hz hp hw y⟩
  rw [norm_eval,bracket_correct]
  exact hR
end Walsh

end Katznelson.Lifting.Averaging
end
