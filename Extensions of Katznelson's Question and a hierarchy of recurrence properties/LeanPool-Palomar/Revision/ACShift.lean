module
public import Revision.ACWord

/-! Taylor translation and subtraction of a common exponent on an entire product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree
open scoped ComplexConjugate
namespace Clock
namespace Word
variable {Z : Process}

def move (q : Poly) (a : ℤ) (w : Word Z) : Word Z :=
  w.map fun l => (taylor a l.1 - q,l.2)

def conjW (w : Word Z) : Word Z := w.map fun l => (l.1,l.2.bar)

theorem raw_move (q : Poly) (a : ℤ) (w : Word Z) (n : ℤ) (y : Z.Y) :
    raw (move q a w) n y = raw w (n+a) (Z.R (-(q.eval n)) y) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change raw ((taylor a l.1 - q,l.2) :: move q a w) n y = _
    rw [raw_cons,raw_cons,ih]
    simp only [eval_sub,taylor_eval,← Z.add]
    rw [sub_eq_add_neg]

theorem raw_conj (w : Word Z) (n : ℤ) (y : Z.Y) :
    raw (conjW w) n y = conj (raw w n y) := by
  induction w with
  | nil => simp [raw,conjW,Signal.const]
  | cons l w ih =>
    change raw ((l.1,l.2.bar) :: conjW w) n y = _
    rw [raw_cons,raw_cons,ih,map_mul]
    rfl

theorem x_translate (w : Word Z) (n a : ℤ) : x (move 0 a w) n = x w (n+a) := by
  unfold x
  congr 1
  apply Signal.ext; intro y
  rw [raw_move,eval_zero,neg_zero,Z.zero]

def both (q : Poly) (a c : ℤ) (w : Word Z) : Word Z :=
  move q c w ++ conjW (move q a w)

theorem used {w : Word Z} {F : Set Poly} {s : Set ℤ} (h : Active F w)
    (q : Poly) {a c : ℤ} (ha : a ∈ s) (hc : c ∈ s) :
    Uses (derived F s q) (both q a c w) := by
  intro l hl
  rcases List.mem_append.mp hl with hl|hl
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
    exact ⟨_,(h m hm).1,(h m hm).2,c,hc,rfl⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hk
  exact ⟨_,(h m hm).1,(h m hm).2,a,ha,rfl⟩
end Word
end Clock

end Katznelson.Lifting.Averaging
end
