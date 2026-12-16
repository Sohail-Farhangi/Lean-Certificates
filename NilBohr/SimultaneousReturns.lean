module

public import NilBohr.ProLimits
public import NilBohr.TopologicalReturnTimes
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Arithmetic return neighborhoods and finite families of multiples

The finite-stage return-neighborhood theorem implies the multiple-return
conclusion directly. Dilating the argument of a special generalized polynomial
changes the coefficient at every level of the expression. Taking the family of
all these dilates reduces the desired simultaneous returns to Definition 1.6.
-/

@[expose] public section
noncomputable section

namespace NilBohr

/-- Substitute q·t for t throughout a special generalized polynomial. -/
def SpecialGP.dilateInput (q : ℝ) : SpecialGP → SpecialGP
  | .atom a w hw => .atom (a * q ^ w) w hw
  | .nest a w hw Q => .nest (a * q ^ w) w hw (Q.dilateInput q)

theorem SpecialGP.eval_dilateInput (q t : ℝ) (P : SpecialGP) :
    (P.dilateInput q).eval t = P.eval (q * t) := by
  induction P with
  | atom a w hw => simp only [dilateInput, eval, mul_pow, mul_assoc]
  | nest a w hw Q ih => simp only [dilateInput, eval, ih, mul_pow, mul_assoc]

/-- Simultaneous positive multiples in a fixed arithmetic neighborhood. -/
theorem NilBohrRecurrent.simultaneous {S : Set ℕ} (hs : NilBohrRecurrent S)
    {m : ℕ} (hm : 0 < m) (P : Fin m → SpecialGP) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    ∃ d ∈ S, 0 < d ∧ ∀ j : ℕ, 0 < j → j ≤ ℓ → j * d ∈ specialNeighborhood P ε := by
  let e : Fin m × Fin (ℓ + 1) ≃ Fin (m * (ℓ + 1)) := finProdFinEquiv
  let Q : Fin (m * (ℓ + 1)) → SpecialGP := fun i =>
    (P (e.symm i).1).dilateInput ((e.symm i).2.val : ℝ)
  obtain ⟨d, hd, hS, hQ⟩ := hs _ (Nat.mul_pos hm (Nat.succ_pos ℓ)) Q ε hε
  refine ⟨d, hS, hd, ?_⟩
  intro j hj hjℓ
  refine ⟨Nat.mul_pos hj hd, fun i => ?_⟩
  simpa only [Q, Equiv.symm_apply_apply, SpecialGP.eval_dilateInput, Nat.cast_mul] using
    hQ (e (i, ⟨j, Nat.lt_succ_of_le hjℓ⟩))

namespace NilSystems

open ProLimits TopologicalReturnTimes TopologicalSpace

/-- The precise return-neighborhood property of Theorem 4.1 for a class K. -/
def Theorem41 (K : SystemClass) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), K X T → ForwardMinimal T →
    ∀ x : X, HasSpecialReturnNeighborhoods T x

variable {K : SystemClass} {S : Set ℕ}

/-- The dual characterization by recurrence. In the reverse implication,
apply pointwise recurrence to the complement of a return set. -/
theorem theorem41_iff :
    Theorem41 K ↔ (∀ S : Set ℕ, NilBohrRecurrent S → Pointwise K S) := by
  constructor
  · intro h S hs X _ _ _ _ T hK hT x U hU hx
    obtain ⟨m, hm, P, ε, hε, hsub⟩ := h X T hK hT x U hU hx
    obtain ⟨d, hd, hdS, hP⟩ := hs m hm P ε hε
    exact ⟨d, hdS, hsub ⟨hd, hP⟩⟩
  · intro h X _ _ _ _ T hK hT x U hU hx
    let A := returnTimes T x U
    have hnot : ¬ NilBohrRecurrent Aᶜ := by
      intro hs
      obtain ⟨d, hd, hp, hdU⟩ := h _ hs X T hK hT x U hU hx
      exact hd ⟨hp, hdU⟩
    by_contra hn
    apply hnot
    intro m hm P ε hε
    have hf : ¬ specialNeighborhood P ε ⊆ A :=
      fun hsub => hn ⟨m, hm, P, ε, hε, hsub⟩
    obtain ⟨d, hd, hA⟩ := Set.not_subset.mp hf
    exact ⟨d, hd.1, hA, hd.2⟩

/-- A single return-neighborhood theorem suffices for every multiple return,
without any further input from a theorem comparing the two kinds of recurrence. -/
theorem multiple_of_theorem41 (h : Theorem41 K) (hs : NilBohrRecurrent S) :
    Multiple K S := by
  intro X _ _ _ _ T hK hT U hU hne ℓ _
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, hm, P, ε, hε, hsub⟩ := h X T hK hT x U hU hx
  obtain ⟨d, hdS, hd, hP⟩ := hs.simultaneous hm P hε ℓ
  refine ⟨d, hdS, hd, x, ?_⟩
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simpa using hx
  · exact (hsub (hP j hpos hj)).2

/-- Positive multiples recurrence passes to all inverse limits of K-systems. -/
theorem pro_multiple_of_theorem41 (h : Theorem41 K) (hs : NilBohrRecurrent S) :
    Multiple (IsPro K) S :=
  multiple_iff.mpr (multiple_of_theorem41 h hs)

/-- The arithmetic neighborhood conclusion itself persists on inverse limits. -/
theorem pro_theorem41_iff : Theorem41 (IsPro K) ↔ Theorem41 K := by
  rw [theorem41_iff, theorem41_iff]
  simp only [pointwise_iff]

end NilSystems
end NilBohr
