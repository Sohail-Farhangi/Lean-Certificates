module

public import Sharp.Local

/-! # The exact CRT difference set, including the wraparound representative -/

@[expose] public section

noncomputable section
open Finset

namespace Sharp

namespace Moduli
variable {n d r : ℕ} (m : Moduli n)

theorem D_finite (d : ℕ) : (m.D d).Finite :=
  (Set.finite_Iio m.Q).subset (fun _ h => h.2.1)

theorem D_nonempty (hd : 0 < d) (hdn : d ≤ n) : (m.D d).Nonempty := by
  obtain ⟨x,hx⟩ := realize_wt hdn
  exact ⟨_, m.edge (x := x) (y := 0) hd (by rw [distH, add_zero, hx])⟩

theorem Q_mod (i : Fin n) : (m.Q:ℤ) ≡ 0 [ZMOD m.q i] := by
  rw [Int.modEq_zero_iff_dvd]
  exact_mod_cast (dvd_prod_of_mem m.q (mem_univ i))

theorem D_wrap (hr : r ∈ m.D d) : m.Q - r ∈ m.D d := by
  obtain ⟨hp,hq,hc,hd⟩ := hr
  have he (i) : ((m.Q-r:ℕ):ℤ) ≡ -(r:ℤ) [ZMOD m.q i] := by
    rw [Nat.cast_sub hq.le]
    simpa using (m.Q_mod i).sub (Int.ModEq.refl (r:ℤ))
  refine ⟨by omega,by omega,?_,?_⟩
  · intro i
    rcases hc i with h|h|h
    · exact Or.inl ((he i).trans (by simpa using h.neg))
    · exact Or.inr (Or.inr ((he i).trans h.neg))
    · exact Or.inr (Or.inl ((he i).trans (by simpa using h.neg)))
  · have h (i) : ((m.Q-r:ℕ):ℤ) ≡ 0 [ZMOD m.q i] ↔ (r:ℤ) ≡ 0 [ZMOD m.q i] :=
      ⟨fun e => by simpa using ((he i).symm.trans e).neg,
        fun e => (he i).trans (by simpa using e.neg)⟩
    simp only [h,hd]

/-- At each of n-d zero coordinates a distinct positive prime divides r.
Even the crude count of possible divisors suffices for escape at all scales. -/
theorem D_large (hr : r ∈ m.D d) : n ≤ d + r + 1 := by
  let P := fun i => ¬ (r:ℤ) ≡ 0 [ZMOD m.q i]
  let J := univ.filter (fun i => ¬ P i)
  have he : d + #J = n := by
    rw [← hr.2.2.2]
    simpa only [J, P, card_univ,Fintype.card_fin] using
      card_filter_add_card_filter_not (s := univ) P
  have hsub : J.image m.q ⊆ range (r+1) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have hi' : (r:ℤ) ≡ 0 [ZMOD m.q i] := not_not.mp (mem_filter.mp hi).2
    have hd : m.q i ∣ r := by exact_mod_cast Int.modEq_zero_iff_dvd.mp hi'
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hr.1 hd))
  have h := card_le_card hsub
  rw [card_image_of_injective _ m.inj,card_range] at h
  omega

end Moduli

end Sharp
