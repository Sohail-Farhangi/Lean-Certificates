module
public import Revision.YDBasic

/-! Normalized changes under a scalar dilation, with coefficients in the label ring. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
variable {F : Set Poly} {κ : Type}
def atN (n : ℕ) : R := (n : R)
def d (p : Poly) (n : ℕ) : R := p.eval (atN n) - p.eval 0

theorem d_zero (p : Poly) : d p 0 = 0 := by simp [d,atN]

theorem d_const (p : Poly) (hp : p.natDegree = 0) (n : ℕ) : d p n = 0 := by
  unfold d
  rw [eq_C_of_natDegree_eq_zero hp,eval_C,eval_C,sub_self]

theorem d_diff (p b : Poly) (n h : ℕ) :
    d (taylor (atN n) p - b) h = d p (n+h) - d p n - d b h := by
  unfold d
  rw [eval_sub,eval_sub,taylor_eval,taylor_eval,zero_add,
    show atN h + atN n = atN (n+h) by simp [atN,add_comm]]
  abel

def Winner (F : Set Poly) (c : R → κ) (x : R) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ F, c (x+d p n) = c x

def Focus (F : Set Poly) (c : R → κ) (x : R) (N : Set ℕ) (s : Finset κ) : Prop :=
  ∀ a ∈ s, ∃ n ∈ N, 0 < n ∧ ∀ p ∈ F, p.natDegree ≠ 0 → c (x+d p n) = a

def Uniform (F : Set Poly) : Prop :=
  ∀ (κ : Type) [Fintype κ], ∃ (D : Set R) (N : Set ℕ), D.Finite ∧ N.Finite ∧
    ∀ c : R → κ, ∃ x ∈ D, ∃ n ∈ N, Winner F c x n

end Katznelson.Lifting.Averaging.FinitePattern
end
