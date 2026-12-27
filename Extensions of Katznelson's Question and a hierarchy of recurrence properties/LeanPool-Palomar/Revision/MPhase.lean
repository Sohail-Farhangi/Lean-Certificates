module
public import Revision.MSplit
public import Revision.MAdd

/-! Triangularity yields a genuine group multiplier over every prefix. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain



variable {n k : ℕ} {g : Motion (X n)} {d : Base}
    {Y : Type} [TopologicalSpace Y] {S : System Y}

namespace Model
variable (C : Model g (k+1) S) (hk : k < n)
def phase (g : Motion (X n)) (hk : k < n) (j : ℤ) (z : Trunc n k) : Pool :=
  ((g^j).home z.val).2 ⟨k,hk⟩

theorem phase_cont (j : ℤ) : Continuous (phase g hk j) :=
  (continuous_apply _).comp ((g^j).home.continuous.comp continuous_subtype_val).snd

theorem pairMap_acts (h : Tri g d) (j : ℤ) (y : Y) :
    C.pairMap hk (S j y) = (lower h k j (C.pairMap hk y).1,
      phase g hk j (C.pairMap hk y).1 * (C.pairMap hk y).2) := by
  refine Prod.ext ((C.step h hk).2.2.1 j y) ?_
  let i : Fin n := ⟨k,hk⟩
  change (C.r (S j y)).2 i = ((g^j).home (mask k (C.r y))).2 i * (C.r y).2 i
  rw [(C.move j y).2 i (Nat.lt_succ_self _)]
  have ha : Agree k (mask k (C.r y)) (C.r y) :=
    mask_eq.mp (congrArg Subtype.val (take_val (take k (C.r y))))
  have he := (h.zpow j).2 i _ _ ha
  rw [show (mask k (C.r y)).2 i = 1 by simp [mask,i],inv_one,one_mul] at he
  exact inv_mul_eq_iff_eq_mul.mp he

end Model

end Katznelson.Stack
end
