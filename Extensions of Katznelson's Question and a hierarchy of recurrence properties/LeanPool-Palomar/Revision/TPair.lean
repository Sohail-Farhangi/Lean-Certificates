module
public import Revision.TSlot
public import Revision.DGPair

/-! Reading two disjoint windows and realizing both edge differences simultaneously. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {q : ℕ} (A B : Network q) (r : ℕ)
def rightEnd := r + Fintype.card A.L.ι
def scan : Pool →* A.L.G × B.L.G := (peek A.L r).prod (peek B.L (rightEnd A r))
theorem scan_cont : Continuous (scan A B r) :=
  (peek_cont _ _).prodMk (peek_cont _ _)

def leftCode (a : A.V) := encode A.L r (A.tag a)
def rightCode (u : B.V) := encode B.L (rightEnd A r) (B.tag u)
def joint (a b : A.V) (u v : B.V) :=
  (leftCode A r b + -leftCode A r a) + (rightCode A B r v + -rightCode A B r u)

theorem scan_left (a : A.V) : scan A B r (sign (leftCode A r a)) = (A.label a,1) := by
  refine Prod.ext (load_label _ _ _) (funext fun i => ?_)
  change pivot _ ^ (encode A.L r (A.tag a) (slot B.L (rightEnd A r) i)) = _
  rw [outside _ _ _ _ (Or.inr (Nat.le_add_right _ _)),zpow_zero]
  rfl

theorem scan_right (u : B.V) : scan A B r (sign (rightCode A B r u)) = (1,B.label u) := by
  refine Prod.ext (funext fun i => ?_) (load_label _ _ _)
  have h : (slot A.L r i).2 < rightEnd A r := Nat.add_lt_add_left (Fin.isLt _) r
  change pivot _ ^ (encode B.L (rightEnd A r) (B.tag u) (slot A.L r i)) = _
  rw [outside _ _ _ _ (Or.inl h),zpow_zero]
  rfl

theorem scan_joint (a b : A.V) (u v : B.V) (x : Pool) :
    scan A B r (sign (joint A B r a b u v) * x) =
    (A.step a b * (scan A B r x).1,B.step u v * (scan A B r x).2) := by
  simp only [joint,sign_add,sign_neg,map_mul,map_inv,scan_left,scan_right]
  ext1 <;> simp [Network.step]

theorem early (a b : A.V) (u v : B.V) (z : Slot) (h : z.2 < r) :
    sign (joint A B r a b u v) z = 1 := by
  have hh := h.trans_le (show r ≤ rightEnd A r from Nat.le_add_right _ _)
  simp [sign,joint,leftCode,rightCode,outside A.L r _ z (Or.inl h),
    outside B.L (rightEnd A r) _ z (Or.inl hh)]

theorem scan_skip (t : Token) (h : ∀ z : Slot, r ≤ z.2 → t z = 0) :
    scan A B r (sign t) = 1 := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · change pivot _ ^ (t (slot A.L r k)) = _
    rw [h _ (Nat.le_add_right _ _),zpow_zero]
    rfl
  change pivot _ ^ (t (slot B.L (rightEnd A r) k)) = _
  rw [h _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),zpow_zero]
  rfl

end Katznelson.Stack
end
