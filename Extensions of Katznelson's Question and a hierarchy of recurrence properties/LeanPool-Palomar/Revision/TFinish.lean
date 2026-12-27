module
public import Revision.TOnly
public import Revision.TPlan

/-! Section 15. Strictly ergodic witnesses and all translation tests coexist in one system of the required rank bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open NilBohr.Alweiss

variable {n : ℕ}

structure Loaded (c : State n) : Prop where
  rank_bound : RankLE (n+1) (Run c.1)
  strict : Revised.Strict c.1.home
  hom : ∀ i : Fin n, ∀ d e : Token, c.2 (i,d+e) = c.2 (i,d)*c.2 (i,e)
  hits : Demands c
  fixed : ∀ i : Fin n, i.val+1 = n → c.2 (i,stop) = J i stop

theorem section15 (n : ℕ) : ∃ c : State n, Loaded c := by
  have h : ∀ᶠ c in genericF n, ∀ i : Fin n, i.val+1 = n → c.2 (i,stop) = J i stop :=
    eventually_countable_forall.mpr fun i =>
      eventually_countable_forall.mpr fun hi => final_fixed hi stop
  suffices ∀ᶠ c in genericF n, Loaded c from this.exists
  filter_upwards [triangular n, all_tests n,law n,demands n,h] with c hc ht hl hh hf
  exact ⟨rank hc,strict hc ht,hl,hh,hf⟩

namespace Loaded
variable {c : State n} (H : Loaded c)
include H

theorem high {i j : Fin n} (hij : i < j) (d : Token) {q : ℕ} (hq : 2 ≤ q)
    {U : Set (Motion (X n))} (hu : U ∈ 𝓝 (c.2 (j,d))) :
    ∃ (A B : Network q) (r : ℕ), ∀ a b, A.E a b → ∀ u v, B.E u v →
      c.2 (i,joint A B r a b u v) ∈ U := by
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨l,hl⟩ := arbitrarily he
  obtain ⟨A,B,r,h⟩ := H.hits.2 i j hij d q hq l
  exact ⟨A,B,r,fun a b hab u v huv => hε ((h a b hab u v huv).trans hl)⟩

theorem bottom (i : Fin n) (d : Token) (k L : ℕ) {η : ℝ} (hη : 0 < η)
    {U : Set (Motion (X n))} (hu : U ∈ 𝓝 (c.2 (i,d))) :
    ∃ S : Set ℕ, S.Finite ∧ (∃ ε > 0, ε < η ∧ HitsAt S k ε) ∧
      ∀ t ∈ S, L < t ∧ c.1 ^ t ∈ U := by
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨l,hl⟩ := arbitrarily (lt_min he hη)
  obtain ⟨S,hS,hh,h⟩ := H.hits.1 i d k L l
  exact ⟨S,hS,⟨_,small l,(lt_min_iff.mp hl).2,hh⟩,fun t ht =>
    ⟨(h t ht).1,hε ((h t ht).2.trans (lt_min_iff.mp hl).1)⟩⟩

theorem top {i : Fin n} (hi : i.val+1 = n) :
    ∃ U : Set (X n), IsOpen U ∧ U.Nonempty ∧
      ∃ V ∈ 𝓝 (c.2 (i,stop)), ∀ g ∈ V, ∀ x ∈ U, g.home x ∉ U := by
  rw [H.fixed i hi]
  exact escapes i

end Loaded

end Katznelson.Stack
end
