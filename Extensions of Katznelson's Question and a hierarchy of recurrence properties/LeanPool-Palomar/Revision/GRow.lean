module
public import Revision.GColumn

/-! Lattice rows evaluate the centered columns. Reindexing is by the same matrix on each column. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Register
variable (A : Register)

abbrev Row := A.I → A.I → ℤ

def time (r : A.Row) (t : ℤ) := ∑ j, ∑ i, r i j * A.col j t i

def move (t : ℤ) : A.Row →+ A.Row where
  toFun r := fun i j => ∑ k, r k j * A.M t k i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_mul,Finset.sum_add_distrib]

@[simp] theorem time_zero (t : ℤ) : A.time 0 t = 0 := by simp [time]
@[simp] theorem time_add (r q : A.Row) (t : ℤ) :
    A.time (r+q) t = A.time r t + A.time q t := by simp [time,add_mul,sum_add_distrib]

theorem centerSum {I : Type} (S : Finset I) (f : I → Phase) (h : ∀ i, Centered (f i)) :
    Centered (fun t => ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | insert x s hx ih =>
    simp only [sum_insert hx]; exact (h x).add ih

theorem centered (r : A.Row) : IntegralCentered (A.time r) := by
  simp only [IntegralCentered,time,Int.cast_sum,Int.cast_mul]
  exact centerSum _ (fun j t => ∑ i, (r i j:ℝ) * A.col j t i) (fun j =>
    centerSum _ (fun i t => (r i j:ℝ) * A.col j t i) (fun i => A.col_phase j i _))

@[simp] theorem move_at (t : ℤ) (r : A.Row) (i j : A.I) :
    A.move t r i j = ∑ k, r k j * A.M t k i := rfl

theorem compose : ∀ᶠ t in around, ∀ᶠ s in around, ∀ r,
    A.move (t+s) r = A.move s (A.move t r) := by
  filter_upwards [A.mul] with t h
  filter_upwards [h] with s hs r
  funext i j
  simp only [move_at,hs,mul_sum,sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem step : ∀ᶠ t in around, ∀ᶠ s in around, ∀ r,
    A.time r (t+s) = A.time r t + A.time (A.move t r) s := by
  have hh : ∀ᶠ t in around, ∀ᶠ s in around, ∀ j i,
      A.col j (t+s) i = A.col j t i + ∑ k, A.M t i k * A.col j s k := by
    have ha := A.col_add
    simp only [eventually_all] at ha ⊢
    exact ha
  filter_upwards [hh] with t h
  filter_upwards [h] with s hs r
  simp only [time,hs,move_at,mul_add,mul_sum,sum_mul,mul_assoc,sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => Finset.sum_comm

end Register

end Katznelson.Expressions
end
