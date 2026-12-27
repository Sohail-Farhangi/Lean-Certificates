module
public import Revision.XQLinear
public import Revision.ADCollision

/-! Simultaneous polynomial targets and extra polynomial conditions on the factor. Degrees through d share the base target. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

abbrev Pol := Polynomial ℤ

def Center (P : Finset Pol) := ∀ p ∈ P, p.eval 0 = 0

def Proper (F : Finset Pol) := Center F ∧ ∀ p ∈ F, p ≠ 0

variable {X : Type} [MetricSpace X] {T : System X}
structure Ready (T : System X) (F : Finset Pol) (d : ℕ)
    (V : Pol → Set X) (W : Set X) (x : X) : Prop where
  base : IsOpen (V 0)
  opens : ∀ p ∈ F, IsOpen (V p)
  init : x ∈ V 0
  common : ∀ p ∈ F, x ∈ nearSet T (V p)
  zone : IsOpen W
  ambient : Whole T W
  seed : x ∈ W
  low : ∀ p ∈ F, p.natDegree ≤ d → V p = V 0

def Win (T : System X) (F P : Finset Pol) (V : Pol → Set X) (W : Set X) (l : ℤ) :=
  ∃ n : ℤ, l ≤ n ∧ ∃ z ∈ V 0 ∩ W, (∀ p ∈ F, T (p.eval n) z ∈ V p) ∧
    ∀ q ∈ P, T (q.eval n) z ∈ W

def Rich (T : System X) (F : Finset Pol) (d : ℕ) :=
  ∀ V W x, Ready T F d V W x → ∀ P, Center P → ∀ l, Win T F P V W l

theorem nonconstant {F : Finset Pol} (h : Proper F) {p : Pol} (hp : p ∈ F) :
    0 < p.natDegree := by
  by_contra! h'
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h')
  rw [coeff_zero_eq_eval_zero,h.1 _ hp,map_zero] at he
  exact h.2 _ hp he


end Katznelson.Progression
end
