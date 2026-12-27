module
public import Revision.XCProduct

/-! A single increasing subsequence in S for countably many prescribed points, possibly in different systems and with different signed multipliers. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Drive Hull Motion
def JointPointwise (S : Set ℕ) :=
  ∀ {ι : Type} [Countable ι] {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    [∀ i, CompactSpace (Y i)] [∀ i, MetrizableSpace (Y i)]
    (T : ∀ i, System (Y i)), (∀ i, Distal (T i)) →
    ∀ (y : ∀ i, Y i) (m : ι → ℤ), ∃ n : ℕ → ℕ, StrictMono n ∧
    (∀ j, n j ∈ S) ∧ ∀ i, Tendsto (fun j => T i (m i*n j) (y i)) atTop (𝓝 (y i))

theorem Record.joint {X : Set Ω} (C : Record X) : JointPointwise C.S := by
  intro ι _ Y _ _ _ T hd y m
  have hg : go C.T 1 ∈ C.G := subset_closure ⟨1,zpow_one _⟩
  obtain ⟨n,hn,ht,hr⟩ := C.proposition20_2 _ hg _ (tracks_distal T m hd) y
  obtain ⟨N,hN⟩ := eventually_atTop.mp (C.inS hn ht)
  refine ⟨fun j => n (j+N),hn.comp (strictMono_id.add_const N),
    fun j => hN (j+N) (Nat.le_add_left _ _),fun i => ?_⟩
  exact ((continuous_apply i).tendsto _ |>.comp hr).comp (tendsto_add_atTop_nat N)


end Katznelson.ZeroCase
end
