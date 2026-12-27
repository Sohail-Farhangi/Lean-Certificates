module
public import Revision.XDRaw

/-! Only bijective assignments contribute after sufficient diagonal vanishing. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

def assignRow (r : Rows I) : Assign I := (r.1,r.2)

theorem row_inj : Injective (assignRow (I := I)) := by
  rintro ⟨e,s⟩ ⟨d,t⟩ h
  have ht : s = t := congrArg Prod.snd h
  have he : (e : I → I) = d := congrArg Prod.fst h
  exact Prod.ext (Equiv.ext (congrFun he)) ht

variable [Fintype I]
open scoped Classical in
theorem raw_perm (f : R) (p : Form I) {K : M I} (hk : denom g I ^ margin I ∣ K) :
    raw f p K =
      ∑ r : Rows I, rename r.1 (parts r.2 K) * attached f p (assignRow r) := by
  classical
  symm
  refine Finset.sum_of_injOn assignRow row_inj.injOn (fun _ _ => mem_univ _) ?_ (fun _ _ => rfl)
  intro a _ ha
  have h : ¬Injective a.1 := by
    intro hi
    let e := Equiv.ofBijective a.1 (Finite.injective_iff_bijective.mp hi)
    exact ha ⟨(e,a.2),mem_univ _,rfl⟩
  rw [noninjective_zero h _ hk,zero_mul]


end Katznelson.Substitutions
end
