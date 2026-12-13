module
public import Szemeredi.ArrayOrdering

/-!
# Exposing the full base diagram before sampling the residual fields

At position i, observations of the exposed diagram at later positions
carry no extra information about the new residual kernel. This is a
finite induction in the chosen order of the nodes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω : Type*} {m p r s q : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem RelativeTo.trans (h : RelativeTo μ m r p) (g : RelativeTo μ m p q) :
    RelativeTo μ m r q := fun D hD => (h D hD).trans (g D hD)

theorem RelativeTo.swap_order (h : RelativeTo μ m r p) (g : RelativeTo μ s (r ⊔ m) q)
    (hm : m ≤ m₀) (hr : r ≤ m₀) (hs : s ≤ m₀) (hq : q ≤ r) :
    RelativeTo μ m (r ⊔ s) p := by
  have ht := g.shrink hs (sup_le hr hm) le_sup_left hq
  have hi : RelativeTo μ s (r ⊔ m) r :=
    fun D hD => (g D hD).trans (ht D hD).symm
  have h' : RelativeTo μ (r ⊔ m) (r ⊔ s) r := by
    have hb := hi.expose_from (sup_le hr hm) hs le_sup_left le_sup_right le_sup_left
    rw [sup_idem, sup_comm s] at hb
    exact hb
  exact RelativeTo.trans (fun D hD => h' D ((show m ≤ r ⊔ m from le_sup_right) _ hD)) h

variable {n : ℕ}

/-- The first j fields in an ordered finite diagram. -/
abbrev prior (F : Fin n → MeasurableSpace Ω) (j : ℕ) : MeasurableSpace Ω :=
  ⨆ i : Fin n, ⨆ (_ : i.val < j), F i

omit m₀ in
theorem prior_succ (F : Fin n → MeasurableSpace Ω) (i : Fin n) :
    prior F (i.val + 1) = prior F i.val ⊔ F i := by
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · exact le_trans (le_iSup₂_of_le j h le_rfl : F j ≤ prior F i.val) le_sup_left
    · rw [Fin.ext h]; exact le_sup_right
  exact sup_le (iSup_le fun j => iSup_le fun hj =>
    le_iSup₂_of_le j (Nat.lt_succ_of_lt hj) le_rfl)
    (le_iSup₂_of_le i (Nat.lt_succ_self _) le_rfl)

omit m₀ in
theorem prior_all (F : Fin n → MeasurableSpace Ω) : prior F n = ⨆ i, F i :=
  le_antisymm (iSup_le fun i => iSup_le fun _ => le_iSup _ i)
    (iSup_le fun i => le_iSup₂_of_le i i.isLt le_rfl)

omit m₀ in
theorem prior_mono {F H : Fin n → MeasurableSpace Ω} (h : ∀ i, H i ≤ F i)
    {j k : ℕ} (hj : j ≤ k) : prior H j ≤ prior F k :=
  iSup_le fun i => iSup_le fun hi => le_iSup₂_of_le i (hi.trans_le hj) (h i)

omit [IsProbabilityMeasure μ] in
theorem prior_le {F : Fin n → MeasurableSpace Ω} (hf : ∀ i, F i ≤ m₀) (j : ℕ) :
    prior F j ≤ m₀ := iSup_le fun i => iSup_le fun _ => hf i

/-- After exposing the entire H-diagram, F_i can still be sampled from
its old strict parents and H_i alone. P_i denotes the old parents,
Q_i the strict parents in H. -/
theorem expose_diagram (F H P Q : Fin n → MeasurableSpace Ω)
    (hf : ∀ i, F i ≤ m₀) (hh : ∀ i, H i ≤ F i)
    (hp : ∀ i, P i ≤ F i) (hp' : ∀ i, P i ≤ prior F i.val)
    (hq : ∀ i, Q i ≤ prior H i.val)
    (hF : ∀ i, RelativeTo μ (F i) (prior F i.val) (P i))
    (hH : ∀ i, RelativeTo μ (H i) (P i) (Q i))
    (i : Fin n) : RelativeTo μ (F i) (prior F i.val ⊔ ⨆ j, H j) (P i ⊔ H i) := by
  have he := fun j => split_projection (hF j) (hH j) (hf j) (prior_le hf _) (hp j)
    (hp' j) (hh j)
  suffices h : ∀ k, i.val + 1 ≤ k → k ≤ n →
      RelativeTo μ (F i) (prior F i.val ⊔ prior H k) (P i ⊔ H i) by
    simpa only [prior_all] using h n i.isLt le_rfl
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    rw [prior_succ H i, ← sup_assoc, sup_eq_left.mpr (prior_mono hh le_rfl)]
    exact (he i).2
  | succ k hk ih =>
    intro hkn
    let j : Fin n := ⟨k,hkn⟩
    have hj : prior F i.val ⊔ prior H k ⊔ F i ≤ prior F k :=
      sup_le (sup_le (prior_mono (fun _ => le_rfl) (by omega)) (prior_mono hh le_rfl))
        (le_iSup₂_of_le i hk le_rfl)
    have hqj : Q j ≤ prior F i.val ⊔ prior H k := (hq j).trans le_sup_right
    have hs := (he j).1.shrink ((hh j).trans (hf j)) (prior_le hf _) hj (hqj.trans le_sup_left)
    change RelativeTo μ (F i) (prior F i.val ⊔ prior H (j.val+1)) (P i ⊔ H i)
    rw [prior_succ, ← sup_assoc]
    exact (ih (by omega)).swap_order hs (hf _) (sup_le (prior_le hf _)
      (prior_le (fun j => (hh j).trans (hf j)) _)) ((hh j).trans (hf j)) hqj

end Szemeredi.Seeds
