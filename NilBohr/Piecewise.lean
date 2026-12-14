module

public import NilBohr.ClopenDefinitions

/-! # Bounded gaps, thick intervals, and the exceptional set argument -/

@[expose] public section
namespace NilBohr

/-- Every positive interval of length b+1 meets S. -/
def Syndetic (S : Set ℕ) : Prop :=
  ∃ b : ℕ, ∀ a : ℕ, 0 < a → ∃ j ≤ b, a + j ∈ S

def Thick (S : Set ℕ) : Prop :=
  ∀ b : ℕ, ∃ a : ℕ, 0 < a ∧ ∀ j ≤ b, a + j ∈ S

/-- The intersection formulation used before Theorem 1.7. -/
def PiecewiseSyndetic (S : Set ℕ) : Prop :=
  ∃ B C : Set ℕ, Syndetic B ∧ Thick C ∧ S = B ∩ C

theorem Syndetic.piecewise {S : Set ℕ} (h : Syndetic S) : PiecewiseSyndetic S :=
  ⟨S, Set.univ, h, fun _ => ⟨1, one_pos, fun _ _ => trivial⟩, (Set.inter_univ S).symm⟩

theorem PiecewiseSyndetic.mono {S S' : Set ℕ} (h : PiecewiseSyndetic S) (hs : S ⊆ S') :
    PiecewiseSyndetic S' := by
  obtain ⟨B, C, ⟨b, hb⟩, hc, rfl⟩ := h
  refine ⟨B ∪ S', C ∪ S', ⟨b, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, hj, hj'⟩ := hb a ha
    exact ⟨j, hj, Or.inl hj'⟩
  · intro l
    obtain ⟨a, ha, ha'⟩ := hc l
    exact ⟨a, ha, fun j hj => Or.inl (ha' j hj)⟩
  · ext n
    exact ⟨fun hn => ⟨Or.inr hn, Or.inr hn⟩, fun h' =>
      h'.1.elim (fun hn => h'.2.elim (fun hm => hs ⟨hn, hm⟩) id) id⟩

/-- With bounded gaps b on long intervals we can find an arbitrarily long
interval of starts at each of which a translate by at most b hits S. -/
theorem PiecewiseSyndetic.windows {S : Set ℕ} (h : PiecewiseSyndetic S) :
    ∃ b : ℕ, ∀ l : ℕ, ∃ a : ℕ, 0 < a ∧ ∀ t ≤ l, ∃ j ≤ b, a + t + j ∈ S := by
  obtain ⟨B, C, ⟨b, hb⟩, hc, rfl⟩ := h
  refine ⟨b, fun l => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hc (l+b)
  refine ⟨a, ha, fun t ht => ?_⟩
  obtain ⟨j, hj, hj'⟩ := hb (a+t) (by omega)
  exact ⟨j, hj, hj', by rw [Nat.add_assoc]; exact ha' _ (by omega)⟩

/-- Linear case of the set argument in Glasscock et al., Lemma 2.1.
Only finite patterns from A need to reappear syndetically in B. -/
theorem exceptional_not_piecewise {A B : Set ℕ} (hBA : B ⊆ A)
    (h : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ A →
      Syndetic {t | ∀ f ∈ F, f + t ∈ B}) : ¬ PiecewiseSyndetic (A \ B) := by
  classical
  intro hbad
  obtain ⟨b, hb⟩ := hbad.windows
  let P (a : ℕ) := (Finset.range (b+1)).filter fun i => a+i ∈ A
  have hbound : BddAbove (Set.range fun a => (P a).card) := by
    refine ⟨b+1, ?_⟩
    rintro _ ⟨a, rfl⟩
    simpa using Finset.card_filter_le (Finset.range (b+1)) (fun i => a+i ∈ A)
  obtain ⟨a, ha⟩ := Nat.sSup_mem (Set.range_nonempty _) hbound
  let F := (P a).image fun i => a+i
  have hf : (↑F : Set ℕ) ⊆ A := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨l, hl⟩ := h F hf
  obtain ⟨s, hs, hs'⟩ := hb (a+l)
  obtain ⟨t, ht, ht'⟩ := hl s hs
  have old (i : ℕ) (hi : i ∈ P a) : a+(s+t)+i ∈ B := by
    rw [show a+(s+t)+i = a+i+(s+t) by omega]
    exact ht' _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  obtain ⟨j, hj, hj'⟩ := hs' (a+t) (by omega)
  rw [show s+(a+t)+j = a+(s+t)+j by omega] at hj'
  have hlt : P a ⊂ P (a+(s+t)) := by
    refine ⟨fun i hi => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, hBA (old i hi)⟩, ?_⟩
    intro hsub
    exact hj'.2 (old j (hsub (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hj'.1⟩)))
  have hle := le_csSup hbound (Set.mem_range_self (f := fun i => (P i).card) (a+(s+t)))
  exact (Finset.card_lt_card hlt).not_ge (by simpa only [← ha] using hle)

end NilBohr
