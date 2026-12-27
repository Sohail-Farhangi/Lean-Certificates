module
public import Revision.ZAPCover

/-! A reduction cannot jump across the cluster boundary that contains its pivot. -/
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
def Next (Q : Set Poly) (p : Poly) (W : Set Poly) :=
  ∀ x ∈ W, ∃ y ∈ Q, y ≠ p ∧ ∀ d, Near (d+1) y p → Near d x y

theorem Next.cover (h : Next Q p W) (ha : Apart (d+1) Q) (hp : p ∈ Q)
    {l : List Poly} (hc : Cover d Q l) : Cover d W l := by
  intro b hb
  obtain ⟨y,hy,_,he⟩ := h b hb
  obtain ⟨z,hz,hh⟩ := hc y hy
  exact ⟨z,hz,(he d (ha y hy p hp)).trans hh⟩

theorem Next.focused (h : Next Q p W) (ha : Apart (d+1) Q) (hp : p ∈ Q) (a : Poly) :
    Next (region d Q a) p (region d W a) := by
  rintro b ⟨hb,hn⟩
  obtain ⟨y,hy,hy',he⟩ := h b hb
  exact ⟨y,⟨hy,(he d (ha y hy p hp)).symm.trans hn⟩,hy',he⟩
end Branch

end Katznelson.Lifting.Averaging.ZeroMean
end
