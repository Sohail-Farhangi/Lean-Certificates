module
public import Revision.Prescribe
public import Revision.Stride

/-! Theorem C(2), including arbitrary signed multiples. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


open Hull Motion

def LinearPointwise (S : Set ℕ) :=
  ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    (R : System Y), Drive.Distal R → ∀ (y : Y) (V : Set Y), V ∈ 𝓝 y →
    ∀ (k : ℕ) (m : Fin k → ℤ) (N : ℕ), ∃ n ∈ S, N ≤ n ∧ ∀ i, R (m i*n) y ∈ V

variable {X : Set Ω} (C : Record X)

theorem Record.pointwise : LinearPointwise C.S := by
  intro Y τ hY hy R hd y V hv k m N
  have hg : go C.T 1 ∈ C.G :=
    subset_closure ⟨1,zpow_one _⟩
  obtain ⟨n,hn,hg',hr⟩ := C.proposition20_2 _ hg _ (vectors_distal R m hd) (fun i => y)
  have ht (i : Fin k) : ∀ᶠ j in atTop, R (m i * n j) y ∈ V :=
    ((continuous_apply i).tendsto _ |>.comp hr) hv
  obtain ⟨j,hj,h₁,h₂⟩ := ((C.inS hn hg').and ((hn.tendsto_atTop.eventually
    (eventually_ge_atTop N)).and (Filter.eventually_all.mpr ht))).exists
  exact ⟨n j,hj,h₁,h₂⟩

end Katznelson.ZeroCase
end
