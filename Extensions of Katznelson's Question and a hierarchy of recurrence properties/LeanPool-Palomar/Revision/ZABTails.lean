module
public import Revision.ZABRegions
public import Revision.ZABExtract
public import Revision.ZABPair

/-! Support bookkeeping for a product and its shift. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
open Branch
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
namespace Drift
variable (F : Drift φ) {Y : Base φ} {p q r : Poly} {i j : ℕ}
variable {F} {d : ℕ} {Q W : Set Poly} {x y z : R}
variable {n : ℤ}
theorem Comes.within (h : Comes q n Q W) (hw : Within d Q)
    (hq : q.natDegree ≤ d+1) : Within d W := by
  intro t ht
  obtain ⟨u,hu,h'⟩ := h t ht
  rcases h' with h'|h' <;> rw [h']
  · exact hw u hu
  exact spin_within (hw _ hu) hq

theorem Comes.left (h : Comes q n Q W) (p : Poly) :
    Comes q n (insert p Q) (insert p W) := by
  intro a ha
  rcases Set.mem_insert_iff.mp ha with he|he
  · exact ⟨p,Set.mem_insert _ _,Or.inl he⟩
  obtain ⟨u,hu,e⟩ := h _ he
  exact ⟨u,Set.mem_insert_of_mem _ hu,e⟩

theorem Comes.both (h : Comes q n Q W) (p : Poly) :
    Comes q n (insert p Q) (insert (spin q n p) (insert p W)) := by
  intro a ha
  rcases Set.mem_insert_iff.mp ha with he|he
  · exact ⟨p,Set.mem_insert _ _,Or.inr he⟩
  exact h.left p a he

theorem only_one (h : F.Bunch Y i Q z) (hz : Y.e z ≠ 0) (hp : p ∈ Q) :
    (Q \ {p}).Nonempty := by
  by_contra hn
  obtain ⟨a,b,ha,hb,rfl⟩ := h.extract hp
  rw [Set.not_nonempty_iff_eq_empty.mp hn] at hb
  exact hz (by rw [Y.pull _ hb.empty,ha.2,mul_zero])
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
