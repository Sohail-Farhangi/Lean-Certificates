module
public import Revision.ZAResidue

/-! Polynomial clusters modulo bounded degree, with no preferred origin. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
namespace Branch
variable {i d : ℕ} {Q W : Set Poly} {p q a : Poly}

def Near (d : ℕ) (p q : Poly) := (p-q).natDegree ≤ d

theorem Near.refl (d : ℕ) (a : Poly) : Near d a a := by simp [Near]
theorem Near.symm (h : Near d p q) : Near d q p := by
  unfold Near; rwa [← neg_sub p q,natDegree_neg]
theorem Near.trans (h : Near d p q) (h' : Near d q a) : Near d p a := by
  unfold Near; rw [← sub_add_sub_cancel p q a]
  exact plus_degree h h'
theorem Near.up (h : Near d p q) (hd : d ≤ i) : Near i p q := le_trans h hd

def Cover (d : ℕ) (Q : Set Poly) (l : List Poly) := ∀ p ∈ Q, ∃ a ∈ l, Near d p a
def region (d : ℕ) (Q : Set Poly) (a : Poly) := {p ∈ Q | Near d p a}
def Apart (d : ℕ) (Q : Set Poly) := ∀ p ∈ Q, ∀ q ∈ Q, Near d p q
def Distinct (i : ℕ) (Q : Set Poly) := ∀ p ∈ Q, ∀ q ∈ Q, Near i p q → p = q

theorem self_cover (d : ℕ) (h : Q.Finite) : Cover d Q h.toFinset.toList :=
  fun p hp => ⟨p,Finset.mem_toList.mpr (h.mem_toFinset.mpr hp),Near.refl d _⟩
theorem hit {l : List Poly} (hc : Cover d Q (a::l)) (hn : ¬ Cover d Q l) :
    (region d Q a).Nonempty := by
  by_contra he
  apply hn
  intro p hp
  obtain ⟨b,hb,h⟩ := hc _ hp
  rcases List.mem_cons.mp hb with rfl|hb
  · exact (he ⟨p,hp,h⟩).elim
  exact ⟨b,hb,h⟩
end Branch

end Katznelson.Lifting.Averaging.ZeroMean
end
