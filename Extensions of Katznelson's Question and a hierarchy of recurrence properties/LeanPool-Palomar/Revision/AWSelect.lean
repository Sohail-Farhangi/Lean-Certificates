module
public import Revision.AWTrack

/-! Take out every occurrence of the pivot column at once, multiplying its input signals. -/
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

variable {F : Set Col}

theorem factor (p : Col) (l : Track Z) (h : Fit F l) :
    ∃ (f : Field Z) (w : Track Z), Fit (F \ {p}) w ∧
      ∀ t, evaluate l t = evaluate w t * applyCol p t f := by
  induction l with
  | nil =>
    refine ⟨1,[],by simp [Fit],fun t => ?_⟩
    funext x
    apply Disk.ext; intro y
    change (1:Disk Z) y = (1:Disk Z) y * (1:Disk Z) _
    rw [Disk.one_apply,one_mul]
  | cons u l ih =>
    obtain ⟨q,g⟩ := u
    obtain ⟨f,w,hw,he⟩ := ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
    by_cases hq : q = p
    · subst q
      refine ⟨g*f,w,hw,fun t => ?_⟩
      rw [start_pair,he]
      funext x; apply Disk.ext; intro y
      simp only [Pi.mul_apply,Disk.mul_apply,applyCol,Disk.roll_apply]
      ring
    refine ⟨f,(q,g)::w,?_,fun t => ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨h _ List.mem_cons_self,hq⟩
      exact hw _ hu
    rw [start_pair,he,start_pair]
    funext x; apply Disk.ext; intro y
    simp only [Pi.mul_apply,Disk.mul_apply,mul_assoc]

theorem base (l : Track Z) (h : Fit {0} l) (t : ℤ) : evaluate l t = evaluate l 0 := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨q,g⟩ := u
    have he : q = 0 := h _ List.mem_cons_self
    subst q
    rw [start_pair,start_pair,ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu))]
    have hh : applyCol 0 t g = applyCol 0 0 g := by
      funext x; unfold applyCol; rw [Pi.zero_apply,eval_zero,eval_zero]
    rw [hh]

end Walsh

end Katznelson.Lifting.Averaging
end
