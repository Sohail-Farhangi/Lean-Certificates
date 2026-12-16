module
public import Katznelson.CutCount

/-! Finite sums on the integer line, using the shift convention of the dynamical system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

open Finset

def block (m : ℕ) (f : ℤ → ℝ) (x : ℤ) := ∑ i ∈ range m, f (i+x)

theorem block_add (m k : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    block (m+k) f x = block m f x + block k f (m+x) := by
  unfold block
  rw [sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_add,add_comm (m:ℤ) j,add_assoc]

theorem starts (m : ℕ) (f : ℤ → ℝ) (per : ∀ x : ℤ, f (m+x) = f x) (x : ℤ) :
    block m f x = block m f 0 := by
  have hs (a : ℤ) : block m f (1+a) = block m f a := by
    have h := block_add 1 m f a
    rw [add_comm 1 m,block_add m 1] at h
    simp [block,per] at h
    simp only [block]
    linarith
  induction x using Int.induction_on with
  | zero => rfl
  | succ i hi => rw [add_comm,hs,hi]
  | pred i hi => rw [← hs,show 1+(-(i:ℤ)-1) = -(i:ℤ) by ring,hi]

theorem tile (l m : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    block (l*m) f x = ∑ j ∈ range l, block m f ((j:ℤ)*m+x) := by
  induction l with
  | zero => simp [block]
  | succ l ih => rw [Nat.succ_mul,block_add,ih,sum_range_succ,Nat.cast_mul]

end Katznelson.Limit
end
