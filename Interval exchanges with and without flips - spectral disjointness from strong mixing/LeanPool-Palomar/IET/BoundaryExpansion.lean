module

public import IET.BoundaryPrefix
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Expansion by occurrences of a letter with a prescribed prefix gain -/

@[expose] public section

noncomputable section

namespace IET.Prefix

open Finset

variable {ι Δ : Type*} [AddCommGroup Δ] [DecidableEq ι]

theorem row_count [DecidableEq Δ] (g : ι → Δ) (θ : Δ → ℂ) (w : List ι) (b : Δ)
    (i : ι) (s : Finset Δ) (hs : ∀ v, (i,v) ∈ starts g w b → v ∈ s) :
    row g θ w b i = ∑ v ∈ s, ((starts g w b).count (i,v) : ℂ) * θ v := by
  induction w generalizing b with
  | nil => simp [row, starts]
  | cons a w ih =>
    have ht (v) (hv : (i,v) ∈ starts g w (b + g a)) : v ∈ s :=
      hs v (List.mem_cons.mpr (.inr hv))
    rw [row_cons, ih _ ht]
    simp only [starts, List.count_cons, beq_iff_eq, Prod.mk.injEq, Nat.cast_add, add_mul,
      sum_add_distrib]
    by_cases h : a = i
    · subst a
      have hb : b ∈ s := hs b (List.mem_cons.mpr (.inl rfl))
      simp [hb, ite_mul, add_comm]
    · simp [h]

/-- The actual expansion of a row as a finite polynomial with occurrence counts.
Combined with coeff_zero_one this makes every coefficient zero or one. -/
theorem row_expansion [DecidableEq Δ] (g : ι → Δ) (θ : Δ → ℂ) (w : List ι) (i : ι) :
    row g θ w 0 i = ∑ᶠ v, ((starts g w 0).count (i,v) : ℂ) * θ v := by
  let s := ((starts g w 0).map Prod.snd).toFinset
  have hs (v) (hv : (i,v) ∈ starts g w 0) : v ∈ s :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i,v),hv,rfl⟩)
  rw [row_count g θ w 0 i s hs]
  symm
  apply finsum_eq_sum_of_support_subset
  intro v hv
  apply hs
  by_contra h
  apply hv
  simp [List.count_eq_zero.mpr h]

end IET.Prefix

end
