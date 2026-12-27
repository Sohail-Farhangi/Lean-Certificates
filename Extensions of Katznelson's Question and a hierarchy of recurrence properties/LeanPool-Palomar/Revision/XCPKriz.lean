module
public import Revision.XCPDictionary
public import Revision.XCPSharp
public import Katznelson.CoverTest
public import Katznelson.SyndeticBlocks

/-! The deductions from Kříž's independent set used in §§1.1 and 3.2. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped ENNReal BoundedContinuousFunction

theorem density_syndetic {A : Set ℤ} (ha : Syndetic A) : 0 < upperBanach A :=
  (positive_iff A).mpr (positive_syndetic ha)

theorem consequences {R : Set ℕ} {A : Set ℤ} (hr : ChromaticRec R)
    (hi : Independent A R) (ha : 0 < upperBanach A) :
    TopRec R ∧ ¬ MR R ∧ ¬ Syndetic A ∧ (∀ B : Box, ¬ B.region ⊆ Diff A) ∧
      upperBanach A ≤ 1/2 := by
  have ht : TopRec R := hr.diff.top
  have hb := Paper.top_bohr ht
  refine ⟨ht,?_,fun hs => hr.diff A hs hi,?_,?_⟩
  · intro h
    obtain ⟨n,hn,hp,x,hx,hy⟩ := forward h _ ha
    exact hi _ hn hp _ hx hy
  · intro B h
    obtain ⟨n,hn,hp,hn'⟩ := hb B.d B.pos B.ε B.rad B.α
    have he : (n:ℤ) ∈ B.region := fun i => by rw [natCast_zsmul]; exact hn' i
    obtain ⟨x,hx,hy⟩ := h he
    exact hi _ hn hp _ hx hy
  obtain ⟨n,hn,hp,_⟩ := hb 1 Nat.one_pos 1 one_pos 0
  exact half hi n hn hp

end Katznelson.Correspondence
end
