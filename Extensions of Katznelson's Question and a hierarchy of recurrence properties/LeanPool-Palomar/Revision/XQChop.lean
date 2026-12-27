module
public import Revision.XQBend

/-! Families produced in a differencing step, with zero removed separately. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

def chop (F : Finset Pol) (D : Finset ℤ) (b : Pol) :=
  ((F ×ˢ D).image (fun a => bend a.1 a.2 - b)).erase 0

theorem chop_mem {D : Finset ℤ} {q : Pol} :
    q ∈ chop F D b ↔ q ≠ 0 ∧ ∃ p ∈ F, ∃ a ∈ D, q = bend p a - b := by
  simp only [chop,Finset.mem_erase,Finset.mem_image,Finset.mem_product]
  constructor
  · rintro ⟨h,⟨p,a⟩,⟨hp,ha⟩,rfl⟩
    exact ⟨h,p,hp,a,ha,rfl⟩
  rintro ⟨h,p,hp,a,ha,rfl⟩
  exact ⟨h,(p,a),⟨hp,ha⟩,rfl⟩

theorem chopped (D : Finset ℤ) (h : b.eval 0 = 0) : Proper (chop F D b) := by
  refine ⟨?_,fun _ e => (chop_mem.mp e).1⟩
  intro r hr
  obtain ⟨_,p,_,n,_,rfl⟩ := chop_mem.mp hr
  rw [eval_sub,bend_zero,h,sub_zero]

theorem start_mem {D : Finset ℤ} (h : Center F) {p} (hp : p ∈ F) :
    p-b = 0 ∨ p-b ∈ chop F (insert 0 D) b := by
  by_cases he : p-b = 0
  · exact Or.inl he
  exact Or.inr (chop_mem.mpr ⟨he,p,hp,0,by simp,by rw [bend_start (h _ hp)]⟩)


end Katznelson.Progression
end
