module
public import Revision.XCPFrequency

/-! An ergodic law on the actual orbit closure giving the coordinate cylinder at least the upper Banach density. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped ENNReal BoundedContinuousFunction

variable (A : Set ℤ)
theorem law :
    ∃ μ : ProbabilityMeasure (Y A), (shift A).ErgodicLaw μ ∧
      upperBanach A ≤ (μ : Measure (Y A)).real (one A) := by
  let T := shift A
  obtain ⟨μ,hi,hm,he⟩ := Szemeredi.exists_ergodic_maximizer T.run T.cont
    (one A) (clopen A) T.invariant_exists
  refine ⟨μ,⟨hi,he⟩,?_⟩
  by_contra! h
  obtain ⟨δ,hδ,hlt⟩ := exists_between h
  have many (N : ℕ) : ∃ m ≥ N, ∃ a : ℤ, δ < proportion A (m+1) a := by
    obtain ⟨n,hn,hn'⟩ := frequently_atTop.mp
      (frequently_lt_of_lt_limsup (cobounded A) hlt) (N+1)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
    exact ⟨m,by omega,exists_lt_of_lt_ciSup hn'⟩
  choose φ hφ b hb using many
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have sel (n : ℕ) : ∃ a : ℤ, n ∈ Set.range φ → δ < proportion A (n+1) a := by
    by_cases e : n ∈ Set.range φ
    · obtain ⟨i,rfl⟩ := e
      exact ⟨b i,fun _ => hb i⟩
    exact ⟨0,fun hh => (e hh).elim⟩
  choose a ha using sel
  let ρ m := point (atShift A (a m+1))
  obtain ⟨ν,_,ψ,hψ,hν⟩ := isCompact_univ.tendsto_subseq
    (x:=fun i => T.orbitLaw (ρ (φ i)) (φ i)) (fun _ => mem_univ _)
  have hinv := T.weak_invariant ρ (ht.comp hψ.tendsto_atTop) hν
  have hn := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (readOne A)).tendsto ν).comp hν
  have hh : δ ≤ ∫ x, readOne A x ∂(ν : Measure (Y A)) :=
    ge_of_tendsto' hn (fun i => (ha (φ (ψ i)) ⟨_,rfl⟩).le.trans_eq
      (empirical A (a _) _).symm)
  rw [cylinder] at hh
  exact hδ.not_ge (hh.trans (hm ν hinv))

end Katznelson.Correspondence
end
