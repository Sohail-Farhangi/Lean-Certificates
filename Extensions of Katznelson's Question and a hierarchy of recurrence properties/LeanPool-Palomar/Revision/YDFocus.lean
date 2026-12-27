module
public import Revision.YDDiff
public import Revision.YDInduction

/-! A finite collection of earlier colors focused at one base point. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
variable {F : Set Poly} {κ : Type} {c : R → κ} {D : Set R} {N : Set ℕ}
theorem wins {x : R} {s : Finset κ} (hf : Focus F c x N s) (h : c x ∈ s) :
    ∃ n ∈ N, Winner F c x n := by
  obtain ⟨n,hn,hp,he⟩ := hf _ h
  refine ⟨n,hn,hp,fun p hq => ?_⟩
  by_cases hr : p.natDegree = 0
  · rw [d_const p hr,add_zero]
  exact he p hq hr

def Ball (F : Set Poly) (κ : Type) (m : ℕ) :=
  ∃ (D : Set R) (N : Set ℕ), D.Finite ∧ N.Finite ∧
    ∀ c : R → κ, ∃ x ∈ D, (∃ n ∈ N, Winner F c x n) ∨
      ∃ s : Finset κ, s.card = m ∧ Focus F c x N s

theorem start : Ball F κ 0 :=
  ⟨{0},∅,Set.finite_singleton _,Set.finite_empty,fun _ =>
    ⟨0,rfl,Or.inr ⟨∅,rfl,fun _ ha => (Finset.notMem_empty _ ha).elim⟩⟩⟩

def region (F : Set Poly) (D : Set R) (N : Set ℕ) :=
  Set.image2 (fun x (v : Poly × ℕ) => x + d v.1 v.2) D (F ×ˢ insert 0 N)

def labels (N : Set ℕ) := atN '' insert 0 N

def paint (c : R → κ) (P : Set R) (x : R) (v : P) := c (x+v)

theorem preserve {b : Poly} {y x : R} {h n : ℕ}
    (hy : Winner (derived F (labels N) b) (paint c (region F D N)) y h)
    (hx : x ∈ D) (hn : n ∈ insert 0 N) {p : Poly} (hp : p ∈ F) (ht : p.natDegree ≠ 0) :
    c (y+x-d b h+d p (n+h)) = c (y+(x+d p n)) := by
  have hz : x + d p n ∈ region F D N := ⟨x,hx,(p,n),⟨hp,hn⟩,rfl⟩
  have hi : taylor (atN n) p - b ∈ derived F (labels N) b :=
    ⟨p,hp,ht,_,⟨n,hn,rfl⟩,rfl⟩
  have he := congrFun (hy.2 _ hi) ⟨_,hz⟩
  change c (y + d (taylor (atN n) p - b) h + (x + d p n)) = _ at he
  rw [d_diff] at he
  exact (congrArg c (by abel : y+x-d b h+d p (n+h) =
    y + (d p (n+h)-d p n-d b h)+(x+d p n))).trans he

end Katznelson.Lifting.Averaging.FinitePattern
end
