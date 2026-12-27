module
public import Revision.UConfig
public import Mathlib.Data.Multiset.DershowitzManna

/-! A finite family of affine row classes bounds the complexity of a polynomial system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace PET
variable {A : Register}

variable (A) in
abbrev Tag := ℕ × A.Row

def Fits (u : Tag A) (r : A.Row) := A.Below (u.1+1) u.2 ∧ A.Below u.1 (r-u.2)

def Covered (M : Multiset (Tag A)) (F : Set A.Row) :=
  ∀ r ∈ F, r = 0 ∨ ∃ u ∈ M, Fits u r

theorem weaker {k l : ℕ} {a : A.Row} (h : A.Below k a) (he : k ≤ l) :
    A.Below l a := fun i j hi => h i j (he.trans hi)

theorem minus {k : ℕ} {a b : A.Row} (ha : A.Below k a) (hb : A.Below k b) :
    A.Below k (a-b) := by
  intro i j hi
  rw [Pi.sub_apply,Pi.sub_apply,ha i j hi,hb i j hi,sub_zero]

theorem drift {u : Tag A} {r : A.Row} (h : Fits u r) (d : ℤ) :
    A.Below u.1 (A.move d r-u.2) := by
  have h' : A.Below (u.1+1) r := by
    simpa using minus (weaker h.2 (Nat.le_succ _)) (minus
      (a:=(0:A.Row)) (fun i j _ => rfl) h.1)
  have h'' := A.drop d h'
  intro i j hi
  simpa using congrArg₂ (·+·) (h'' i j hi) (h.2 i j hi)

theorem drift_sub {u v : Tag A} {r : A.Row} (h : Fits u r)
    (hv : A.Below (v.1+1) v.2) (he : v.1 ≤ u.1) (d : ℤ) :
    Fits (A:=A) (u.1,u.2-v.2) (A.move d r-v.2) := by
  exact ⟨minus h.1 (weaker hv (Nat.succ_le_succ he)),by
    simpa only [sub_sub_sub_cancel_right] using
      (show A.Below u.1 (A.move d r-v.2-(u.2-v.2)) from by
        rw [sub_sub_sub_cancel_right]; exact drift h d)⟩


end PET

end RegisterAction

end Katznelson.Lifting
end
