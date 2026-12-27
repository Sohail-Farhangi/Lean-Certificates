module
public import Revision.TWindow

/-! Inserting a finite product in unused slots while preserving all previous labels. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable (L : Shape) (r : ℕ)
def slot (k : L.ι) : Slot := (L.width k,r+(Fintype.equivFin L.ι k).val)
theorem slot_inj : Injective (slot L r) := by
  intro a b h
  exact (Fintype.equivFin L.ι).injective (Fin.ext (Nat.add_left_cancel (congrArg Prod.snd h :
    r+(Fintype.equivFin L.ι a).val = r+(Fintype.equivFin L.ι b).val)))

def peek : Pool →* L.G where
  toFun x := fun k => x (slot L r k)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem peek_cont : Continuous (peek L r) := continuous_pi (fun _ => continuous_apply _)

def encode (t : L.ι → ℕ) : Token := ∑ i, Finsupp.single (slot L r i) (t i : ℤ)

theorem encode_here (t : L.ι → ℕ) (i : L.ι) :
    encode L r t (slot L r i) = t i := by
  classical
  simp only [encode,Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · exact fun b _ hb => Finsupp.single_eq_of_ne ((slot_inj L r).ne (Ne.symm hb))
  · simp

theorem outside (t : L.ι → ℕ) (x : Slot)
    (h : x.2 < r ∨ r + Fintype.card L.ι ≤ x.2) : encode L r t x = 0 := by
  simp only [encode,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro i _
  apply Finsupp.single_eq_of_ne
  intro he
  subst x
  simp only [slot] at h
  have := (Fintype.equivFin L.ι i).isLt
  omega

theorem load_label (t : L.ι → ℕ) :
    peek L r (sign (encode L r t)) = L.atTick t := by
  funext i
  change pivot (L.width i+2) ^ (encode L r t (slot L r i)) = _
  rw [encode_here,zpow_natCast]
  rfl

end Katznelson.Stack
end
