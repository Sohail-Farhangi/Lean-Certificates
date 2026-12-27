module
public import Revision.CompactStep
public import Katznelson.NilWord

/-! The finite input to each stage. Every test at the stated complexity is met. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open Set TopologicalSpace Filter Topology
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
open NilBohr.Alweiss Spin CompactGrid

structure Source (G : Type) [Group G] [MetricSpace G] where
  c : G
  central : ∀ g, c*g = g*c
  b : ℕ
  order : 2 ≤ b
  ψ : Spin → G
  cont : Continuous ψ
  step : ∀ x, ψ (rot (root b)*x) = c*ψ x

structure Block (c : G) (T k : ℕ) (δ : ℝ) where
  N : ℕ
  pos : 0 < N
  div : T ∣ N
  S : Set ℕ
  hits : HitsAt S (k+1) δ
  legal : ∀ s ∈ S, T < s ∧ T ∣ s ∧ s < N
  u : ℤ → G
  per : Function.Periodic u N
  slow : ∀ x i : ℤ, |(i:ℝ)| ≤ T → dist (u (x+i)) (u x) < δ
  turn : ∀ x : ℤ, ∀ s ∈ S, dist (u (x+s)) (c*u x) < δ
  R : Tempo (G:=G) N δ δ

theorem block_exists [PathConnectedSpace G] (D : Source G)
    {T : ℕ} (ht : 0 < T) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (Block D.c T k δ) := by
  obtain ⟨ε,hε,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous D.cont) δ hδ
  obtain ⟨W⟩ := Tower.word_exists ht D.order (k+1) hε hδ
  obtain ⟨r⟩ := tempo (G:=G) W.pos hδ hδ
  refine ⟨⟨W.N,W.pos,W.divides,W.S,W.hits,W.legal,D.ψ ∘ W.z,?_,?_,?_,r⟩⟩
  · exact fun x => congrArg D.ψ (W.per x)
  · exact fun x i hi => h (W.slow x i hi)
  intro x s hs
  simp only [Function.comp_apply,← D.step]
  exact h (W.act x s hs)

namespace Block
variable {c : G} {T k : ℕ} {δ : ℝ} (B : Block c T k δ)
def period := B.R.m * B.N
theorem divides : T ∣ B.period := B.div.trans (dvd_mul_left _ _)
theorem grows : T < B.period := by
  have h := B.R.long
  have hn := B.pos
  exact (Nat.le_of_dvd hn B.div).trans_lt (by unfold period; nlinarith)

def pulse (x : ℤ) := B.u x * B.R.h x

theorem pulse_per : Function.Periodic B.pulse B.period := by
  intro x
  have h : B.u (x + (B.period:ℤ)) = B.u x := by
    simpa [period] using B.per.int_mul (B.R.m:ℤ) x
  exact congrArg₂ (· * ·) h (B.R.per x)

end Block

end Katznelson.Drive
end
