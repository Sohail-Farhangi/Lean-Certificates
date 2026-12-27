module
public import Katznelson.Odometer
public import Katznelson.Generator

/-! The odometer as the closure of simultaneous reduction of integers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology


structure Periods where
  T : ℕ → ℕ
  pos : ∀ k, 0 < T k
  start : T 0 = 4
  grow : StrictMono T
  nested : ∀ {k j}, k ≤ j → T k ∣ T j

namespace Periods
variable (P : Periods)

instance nz (k : ℕ) : NeZero (P.T k) := ⟨(P.pos k).ne'⟩
abbrev Ambient := ∀ k, ZMod (P.T k)

def residue : ℤ →+ P.Ambient where
  toFun t := fun _ => t
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

abbrev Base := ↥P.residue.range.topologicalClosure

instance compactBase : CompactSpace P.Base :=
  isCompact_iff_compactSpace.mp
    (isClosed_closure (s := Set.range P.residue)).isCompact

instance measurableBase : MeasurableSpace P.Base := borel P.Base
instance borelBase : BorelSpace P.Base := ⟨rfl⟩

def point : ℤ →+ P.Base where
  toFun t := ⟨P.residue t,subset_closure (Set.mem_range_self t)⟩
  map_zero' := Subtype.ext P.residue.map_zero
  map_add' a b := Subtype.ext (P.residue.map_add a b)

theorem dense : DenseRange P.point := by
  intro x
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact x.property

def coord (k : ℕ) (x : P.Base) := x.val k

theorem coord_cont (k : ℕ) : Continuous (P.coord k) :=
  (continuous_apply k).comp continuous_subtype_val

@[simp] theorem coord_point (k : ℕ) (n : ℤ) : P.coord k (P.point n) = n := rfl

def shift : System P.Base where
  run n x := P.point n + x
  zero x := by rw [map_zero,zero_add]
  add i j x := by rw [map_add,add_assoc]
  cont _ := continuous_const.add continuous_id

@[simp] theorem move (k : ℕ) (n : ℤ) (x : P.Base) :
    P.coord k (P.shift n x) = n + P.coord k x := rfl

@[simp] theorem point_shift (n i : ℤ) :
    P.shift n (P.point i) = P.point (i+n) := by
  rw [add_comm i,map_add]
  rfl

theorem minimal : P.shift.Minimal := by
  intro x U ho hn
  have hx : ((fun y => y + x) ⁻¹' U).Nonempty := by
    obtain ⟨y,hy⟩ := hn
    exact ⟨y-x,by simpa using hy⟩
  exact P.dense.exists_mem_open (ho.preimage (continuous_id.add continuous_const)) hx

theorem coherent {k j : ℕ} (h : k ≤ j) (x : P.Base) :
    ZMod.castHom (P.nested h) (ZMod (P.T k)) (P.coord j x) = P.coord k x := by
  refine P.dense.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_of_discreteTopology).comp (P.coord_cont j)) (P.coord_cont k)
  intro t
  simp

theorem lower {k j : ℕ} (h : k ≤ j) {x y : P.Base} (e : P.coord j x = P.coord j y) :
    P.coord k x = P.coord k y := by rw [← P.coherent h x, ← P.coherent h y,e]

end Periods

end Katznelson.Drive
end
