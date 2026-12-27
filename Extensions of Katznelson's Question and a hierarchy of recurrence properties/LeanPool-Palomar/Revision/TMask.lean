module
public import Revision.TTri

/-! Literal compact factors given by retaining an initial segment of the tower. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n : ℕ}
def mask (k : ℕ) (x : X n) : X n :=
  (x.1,fun i => if i.val < k then x.2 i else 1)

theorem mask_cont (k : ℕ) : Continuous (mask (n := n) k) := by
  refine continuous_fst.prodMk (continuous_pi fun i => ?_)
  by_cases h : i.val < k
  · simp only [h,↓reduceIte]; exact (continuous_apply i).comp continuous_snd
  simp only [h,↓reduceIte]; exact continuous_const

theorem mask_same (k : ℕ) (x : X n) : Agree k x (mask k x) :=
  ⟨rfl,fun i hi => by simp [mask,hi]⟩

theorem mask_eq {k : ℕ} {x y : X n} : mask k x = mask k y ↔ Agree k x y := by
  constructor
  · intro h
    refine ⟨by simpa [mask] using congrArg Prod.fst h,fun i hi => ?_⟩
    simpa [mask,hi] using congrArg (fun z : X n => z.2 i) h
  intro h
  refine Prod.ext h.1 (funext fun i => ?_)
  by_cases hi : i.val < k
  · simp [mask,hi,h.2 i hi]
  simp [mask,hi]

abbrev Trunc (n k : ℕ) := Set.range (mask (n := n) k)
instance compactTrunc (k : ℕ) : CompactSpace (Trunc n k) :=
  isCompact_iff_compactSpace.mp (isCompact_range (mask_cont k))

def take (k : ℕ) (x : X n) : Trunc n k := ⟨mask k x,Set.mem_range_self x⟩
theorem take_cont (k : ℕ) : Continuous (take (n := n) k) :=
  (mask_cont k).subtype_mk _

theorem take_eq {k : ℕ} {x y : X n} : take k x = take k y ↔ Agree k x y :=
  Subtype.ext_iff.trans mask_eq

@[simp] theorem take_val {k : ℕ} (z : Trunc n k) : take k z.val = z := by
  obtain ⟨_,x,rfl⟩ := z
  exact (take_eq.mpr (mask_same k x)).symm

variable {g : Motion (X n)} {d : Base} (h : Tri g d)

theorem recorded (h : Tri g d) (k : ℕ) (j : ℤ) (x : X n) :
    take k ((g^j).home (mask k x)) = take k ((g^j).home x) :=
  (take_eq.mpr ((h.zpow j).same (mask_same k x))).symm

def lower (h : Tri g d) (k : ℕ) : System (Trunc n k) where
  run j z := take k ((g^j).home z.val)
  zero z := by rw [zpow_zero,id_home,take_val]
  add j i z := by
    rw [zpow_add,prod_home]
    exact (recorded h k j _).symm
  cont j := (take_cont _).comp ((g^j).home.continuous.comp continuous_subtype_val)

end Katznelson.Stack
end
