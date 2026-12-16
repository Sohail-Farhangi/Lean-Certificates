module

public import NilBohr.Piecewise
public import NilBohr.FiniteVanDerWaerden
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Syndeticity of the multiple return times of a minimal system

Compactness gives a finite list of translates of an open set covering
the space. Hales-Jewett then produces a multiple return along a nonempty
sum of any prescribed list of steps of sufficiently large length. The
complement of a set with unbounded gaps contains all such finite sums
for a suitable list of positive steps.
-/

@[expose] public section

namespace NilBohr

open Function

/-- Thick sets contain arbitrary finite systems of nonempty subset sums. -/
theorem Thick.subset_sums {A : Set ℕ} (h : Thick A) {ι : Type*} (s : Finset ι) :
    ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧
      ∀ t : Finset ι, t ⊆ s → t.Nonempty → (∑ i ∈ t, w i) ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    intro t ht hne
    exact False.elim (hne.ne_empty (Finset.subset_empty.mp ht))
  | @insert a s ha ih =>
    obtain ⟨w, hw, hsum⟩ := ih
    obtain ⟨b, hb, hwin⟩ := h (∑ i ∈ s, w i)
    let w' (i : ι) := if i = a then b else w i
    have heq (u : Finset ι) (hu : u ⊆ s) : (∑ i ∈ u, w' i) = ∑ i ∈ u, w i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hia : i ≠ a := fun hia => ha (hia ▸ hu hi)
      exact ite_eq_right hia
    refine ⟨w', fun i => by unfold w'; split; exact hb; exact hw i, ?_⟩
    intro t ht hne
    by_cases ha' : a ∈ t
    · have herase : t.erase a ⊆ s := by
        intro i hi
        obtain ⟨hia, hit⟩ := Finset.mem_erase.mp hi
        exact (Finset.mem_insert.mp (ht hit)).resolve_left hia
      rw [← Finset.sum_erase_add _ _ ha', heq _ herase, show w' a = b by simp [w'],
        Nat.add_comm]
      exact hwin _ (Finset.sum_le_sum_of_subset herase)
    · have hsub : t ⊆ s := by
        intro i hi
        exact (Finset.mem_insert.mp (ht hi)).resolve_left (fun e => ha' (e ▸ hi))
      rw [heq _ hsub]
      exact hsum _ hsub hne

theorem thick_compl_of_not_syndetic {A : Set ℕ} (h : ¬ Syndetic A) : Thick Aᶜ := by
  unfold Syndetic at h
  push Not at h
  exact h

namespace SyndeticReturns

/-- A weighted sum sends a combinatorial line to an arithmetic progression
whose difference is the sum of the weights on the variable positions. -/
theorem weighted_sum {ι : Type*} [Fintype ι] {m : ℕ}
    (L : Combinatorics.Line (Fin m) ι) (w : ι → ℕ) (j : Fin m) :
    (∑ i, (L j i).val * w i) =
      (∑ i, ((L.idxFun i).map Fin.val).getD 0 * w i) +
      j.val * ∑ i ∈ Finset.univ.filter (fun i => L.idxFun i = none), w i := by
  classical
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  cases hi : L.idxFun i with
  | none => simp [hi]
  | some a => simp [hi]

/-- The set of positive differences of monochromatic progressions of a
fixed length in any finite coloring has bounded gaps. -/
theorem syndetic_colored_steps {κ : Type*} [Finite κ] (c : ℕ → κ) (ℓ : ℕ) :
    Syndetic {d | 0 < d ∧ ∃ a : ℕ, ∀ j : ℕ, j ≤ ℓ → c (a + j*d) = c a} := by
  classical
  by_contra h
  obtain ⟨ι, inst, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin (ℓ + 1)) κ
  let _ : Fintype ι := inst
  obtain ⟨w, hw, hsum⟩ :=
    (thick_compl_of_not_syndetic h).subset_sums (Finset.univ : Finset ι)
  obtain ⟨L, color, hL⟩ := hι (fun v => c (∑ i, (v i).val * w i))
  let I := Finset.univ.filter (fun i => L.idxFun i = none)
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ := L.proper
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let d := ∑ i ∈ I, w i
  let a := ∑ i, ((L.idxFun i).map Fin.val).getD 0 * w i
  have hmono (j : ℕ) (hj : j ≤ ℓ) : c (a + j * d) = color := by
    rw [show a + j*d = ∑ i, (L ⟨j, Nat.lt_succ_of_le hj⟩ i).val * w i from
      (weighted_sum L w ⟨j, Nat.lt_succ_of_le hj⟩).symm]
    exact hL _
  have hd : 0 < d := Finset.sum_pos (fun i _ => hw i) hI
  have hbase : c a = color := by simpa using hmono 0 (Nat.zero_le _)
  exact hsum I (Finset.subset_univ I) hI
    ⟨hd, a, fun j hj => (hmono j hj).trans hbase.symm⟩

end SyndeticReturns

theorem Syndetic.mono {A B : Set ℕ} (h : Syndetic A) (hsub : A ⊆ B) : Syndetic B := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun a ha => ?_⟩
  obtain ⟨j, hj, hmem⟩ := hb a ha
  exact ⟨j, hj, hsub hmem⟩

/-- Every multiple return set of a nonempty open set of a compact minimal
system is syndetic, at every finite order. -/
theorem syndetic_multipleReturns {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hmin : ForwardMinimal T) (U : Set X) (ho : IsOpen U)
    (hne : U.Nonempty) (ℓ : ℕ) : Syndetic (multipleReturns T U ℓ) := by
  classical
  let V (n : ℕ) := ((T : X → X)^[n]) ⁻¹' U
  have hV : (Set.univ : Set X) ⊆ ⋃ n, V n := by
    intro x _
    obtain ⟨n, _, hn⟩ := hmin x U ho hne
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V
    (fun n => ho.preimage (T.continuous.iterate n)) hV
  obtain ⟨x, _⟩ := hne
  have hchoice : ∀ n : ℕ, ∃ i : ↥F, T^[n] x ∈ V i.val := by
    intro n
    obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ (T^[n] x)))
    exact ⟨⟨i, hi⟩, hi'⟩
  choose c hc using hchoice
  apply (SyndeticReturns.syndetic_colored_steps c ℓ).mono
  rintro d ⟨hd, a, hmono⟩
  refine ⟨hd, T^[(c a).val + a] x, ?_⟩
  intro j hj
  have h := hc (a + j*d)
  rw [hmono j hj] at h
  change T^[(c a).val] (T^[a + j*d] x) ∈ U at h
  rw [← iterate_add_apply] at h ⊢
  rwa [show j*d + ((c a).val + a) = (c a).val + (a + j*d) by omega]

end NilBohr
