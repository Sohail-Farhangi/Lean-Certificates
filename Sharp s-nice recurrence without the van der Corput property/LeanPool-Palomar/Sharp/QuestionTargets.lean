module

public import Sharp.Statements
public import Sharp.IPTrimming
public import Sharp.SignedTimes

/-! # Auxiliary equivalences stated in Section 5 -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Section 5, the two conventions for finite-sums generators. -/
theorem generators (B : Set ℕ) : Paper.IP₀ B ↔ Paper.increasingIP₀ B := by
  exact Paper.ip₀_iff_strict

/-- The finite-rank characterization of the dual class in Section 5. -/
theorem dual_IP (R : Set ℕ) :
    (∀ B : Set ℕ, Paper.IP₀ B → ∃ u ∈ B, u ∈ R) ↔
      ∃ r : ℕ, ∀ x : Fin r → ℕ, (∀ i, 0 < x i) → ∃ u ∈ Paper.FS x, u ∈ R := by
  exact Paper.ip₀_dual R

/-- The stated equivalence of Question 5.2 with Zelada's Question 1.4, polynomial by
polynomial. This does not assert that the equivalent statements are true. -/
theorem question_5_2_iff_zelada_1_4 (p : Polynomial ℤ) (hp : p ≠ 0) (_hp₀ : p.eval 0 = 0) :
    Paper.question52 p ↔ Paper.zelada14 p := by
  constructor
  · intro hr X _ _ μ _ T hT A hA ha
    refine Paper.uniform_by_trimming (fun n => Paper.integerIterate T (p.eval (n:ℤ)))
      ?_ hA ha ?_
    · intro n
      unfold Paper.integerIterate
      split
      · exact T.symm.measurable.iterate _
      · exact T.measurable.iterate _
    · intro D _ hD hd B hB
      obtain ⟨_,⟨n,hn,_,rfl⟩,he⟩ := hr B hB μ T hT D hD hd
      refine ⟨n,hn,?_⟩
      apply pos_iff_ne_zero.mpr
      intro e
      have h := (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr e
      rw [Paper.signed_corr hT hD] at h
      exact he.ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp h)
  · intro hz B hB X _ _ μ _ T hT A hA ha
    obtain ⟨N,hN⟩ := Paper.eval_eventually_nonzero hp
    obtain ⟨c,hc,h⟩ := hz μ T hT A hA ha
    obtain ⟨n,⟨hn,hbig⟩,he⟩ := h _ (hB.tail N)
    rw [Paper.signed_corr hT hA] at he
    refine ⟨_,⟨n,hn,hN n hbig,rfl⟩,pos_iff_ne_zero.mpr ?_⟩
    intro e
    exact (hc.trans he).ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).mpr e)

end Certified

end Sharp
