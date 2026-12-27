module
public import Revision.AAction

/-! The averaging windows and the compact-rotation consequence of the one-frequency hypothesis. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

def Hits (V : Times) :=
  ∀ {K : Type} [Group K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
     (g : K), ∃ n : ℕ → ℕ, (∀ i, (n i : ℤ) ∈ V i) ∧
       Tendsto (fun i => g^(n i + 1)) atTop (𝓝 1)

structure Windows (V : Times) : Prop where
  anti : Antitone V
  pos : ∀ i, ∀ v ∈ V i, 0 ≤ v
  plus : ∀ i, ∀ v ∈ V (i+1), ∀ w ∈ V (i+1), v+w ∈ V i
  turn : ∀ t : Torus, ∃ n : ℕ → ℤ, (∀ i, n i ∈ V i) ∧
    Tendsto (fun i => (n i+1) • t) atTop (𝓝 0)

theorem Windows.inhabited {V : Times} (h : Windows V) (r : ℕ) : (V r).Nonempty := by
  obtain ⟨n,hn,_⟩ := h.turn 0
  exact ⟨_,hn r⟩

end Katznelson.Lifting.Averaging
end
